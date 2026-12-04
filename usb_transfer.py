#!/usr/bin/env python3
"""Relay 1.1.1 | USB tether file sharing. Python 3.9+, standard library only.
Run: python usb_transfer.py [--ip 192.168.x.x] [--port 8765] [--folder PATH]
Keep USB tethering on. Use only on a trusted network: local HTTP is not encrypted.
"""
import argparse, json, ipaddress, mimetypes, os, re, secrets, shutil, socket
import subprocess, threading, time, webbrowser, zipfile, tempfile
from pathlib import Path
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlsplit, parse_qs, quote

VERSION = '1.1.1'
CHUNK = 4 * 1024 * 1024
MAX_FILE = 100 * 1024**3
LOCK = threading.RLock()
CHANGED = threading.Condition(LOCK)
LIVE = {}
from functools import lru_cache
TOKEN = secrets.token_hex(16)
FILES, NOTES, ACTIVE = {}, [], {}
ROOT = None
PARTIAL = None
SEEN = {}
PHONE_URL = ''
HOSTS = set()

# QR version 4-L, byte mode, one Reed-Solomon block, mask 0. No remote service.
@lru_cache(maxsize=8)
def qr_svg(s):
    data = s.encode('ascii')
    if len(data) > 78:
        raise ValueError('Pairing URL too long')
    bits = '0100' + format(len(data), '08b') + ''.join(format(x, '08b') for x in data)
    bits += '0' * min(4, 640-len(bits))
    bits += '0' * (-len(bits) % 8)
    words = [int(bits[i:i+8], 2) for i in range(0,len(bits),8)]
    words += [236 if i%2 == 0 else 17 for i in range(80-len(words))]
    def mul(a,b):
        v=0
        while b:
            if b&1: v ^= a
            a <<= 1
            if a&256: a ^= 285
            b >>= 1
        return v
    g=[1]; root=1
    for _ in range(20):
        h=[0]*(len(g)+1)
        for i,v in enumerate(g): h[i]^=v; h[i+1]^=mul(v,root)
        g=h; root=mul(root,2)
    rem=words+[0]*20
    for i in range(80):
        f=rem[i]
        for j,v in enumerate(g): rem[i+j]^=mul(v,f)
    stream=''.join(format(x,'08b') for x in words+rem[-20:])+'0000000'
    n=33; m=[[None]*n for _ in range(n)]
    def put(x,y,v):
        if 0<=x<n and 0<=y<n: m[y][x]=int(bool(v))
    for cx,cy in ((3,3),(29,3),(3,29)):
        for dy in range(-4,5):
            for dx in range(-4,5): put(cx+dx,cy+dy,max(abs(dx),abs(dy)) not in (2,4))
    for i in range(8,n-8): put(i,6,i%2==0); put(6,i,i%2==0)
    for dy in range(-2,3):
        for dx in range(-2,3): put(26+dx,26+dy,max(abs(dx),abs(dy))!=1)
    fmt=0x77c4
    for i in range(6): put(8,i,(fmt>>i)&1)
    put(8,7,(fmt>>6)&1); put(8,8,(fmt>>7)&1); put(7,8,(fmt>>8)&1)
    for i in range(9,15): put(14-i,8,(fmt>>i)&1)
    for i in range(8): put(n-1-i,8,(fmt>>i)&1)
    for i in range(8,15): put(8,n-15+i,(fmt>>i)&1)
    put(8,n-8,1)
    pos=0; right=n-1; up=True
    while right>0:
        if right==6: right-=1
        for y in (range(n-1,-1,-1) if up else range(n)):
            for x in (right,right-1):
                if m[y][x] is None:
                    put(x,y,int(stream[pos]) ^ ((x+y)%2==0)); pos+=1
        right-=2; up=not up
    assert pos==len(stream)
    path=''.join(f'M{x+4} {y+4}h1v1h-1z' for y,row in enumerate(m) for x,v in enumerate(row) if v)
    return f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 41 41" shape-rendering="crispEdges"><rect width="41" height="41" fill="white"/><path d="{path}" fill="black"/></svg>'


def detect_ip():
    if os.name=='nt':
        try:
            cmd="Get-NetIPAddress -AddressFamily IPv4 | Where-Object {$_.IPAddress -notlike '169.254.*' -and $_.IPAddress -ne '127.0.0.1'} | Select-Object IPAddress,InterfaceIndex,InterfaceAlias | ConvertTo-Json -Compress"
            out=subprocess.check_output(['powershell','-NoProfile','-Command',cmd],timeout=8,text=True,encoding='utf-8',errors='replace',creationflags=getattr(subprocess,'CREATE_NO_WINDOW',0))
            rows=json.loads(out); rows=rows if isinstance(rows,list) else [rows]
            cmd="Get-NetAdapter | Select-Object ifIndex,InterfaceDescription | ConvertTo-Json -Compress"
            raw=json.loads(subprocess.check_output(['powershell','-NoProfile','-Command',cmd],timeout=8,text=True,encoding='utf-8',errors='replace',creationflags=getattr(subprocess,'CREATE_NO_WINDOW',0)))
            desc={x['ifIndex']:x['InterfaceDescription'] for x in (raw if isinstance(raw,list) else [raw])}
            for x in rows:
                if re.search(r'RNDIS|USB|tether|remote NDIS',str(x['InterfaceAlias'])+' '+str(desc.get(x['InterfaceIndex'],'')),re.I): return x['IPAddress']
        except (OSError,ValueError,KeyError,TypeError,subprocess.SubprocessError): pass
    try:
        with socket.socket(socket.AF_INET,socket.SOCK_DGRAM) as s:
            s.connect(('192.0.2.1',9)); return s.getsockname()[0]
    except OSError: return '127.0.0.1'


def safe_name(name):
    name=re.sub(r'[\x00-\x1f\x7f<>:"/\\|?*]', '_',str(name)).strip(' .')[:160].rstrip(' .') or 'file'
    if re.match(r'^(CON|PRN|AUX|NUL|COM[1-9]|LPT[1-9])(?:\.|$)',name,re.I): name='_'+name
    return name


def save():
    tmp=ROOT/'history.tmp'
    tmp.write_text(json.dumps({'files':list(FILES.values()),'notes':NOTES},ensure_ascii=True),encoding='utf-8')
    os.replace(tmp,ROOT/'history.json')


def folder(role): return ROOT/('To phone' if role=='pc' else 'Received on PC')
def file_path(f):
    p=folder(f['from'])/f['stored']
    if p.is_symlink(): raise Problem(403,'Linked files are not shared')
    return p
def unique_path(d,name):
    p=d/name; k=1
    while p.exists():
        p=d/(Path(name).stem+f' ({k})'+Path(name).suffix); k+=1
    return p


def initialize(root):
    global ROOT,PARTIAL
    ROOT=root.resolve(); ROOT.mkdir(parents=True,exist_ok=True)
    for r in ('pc','phone'): folder(r).mkdir(exist_ok=True)
    (ROOT/'partial').mkdir(exist_ok=True)
    PARTIAL=ROOT/'partial'/TOKEN; PARTIAL.mkdir(exist_ok=True)
    # Incomplete uploads are resumable during a running session, not after a restart.
    try:
        v=json.loads((ROOT/'history.json').read_text(encoding='utf-8'))
        for f in v.get('files',[]):
            if f['from'] in ('pc','phone') and safe_name(f['stored'])==f['stored'] and not (folder(f['from'])/f['stored']).is_symlink() and file_path(f).is_file(): FILES[f['id']]=f
        NOTES.extend(v.get('notes',[])[:200])
    except (OSError,ValueError,KeyError,TypeError): pass


class Problem(Exception):
    def __init__(self,status,message): self.status=status; self.message=message


def live_state():
    # Keep all unfinished transfers visible, plus recent transfers from this session.
    ids=list(dict.fromkeys(list(ACTIVE)+list(LIVE)[-200:]))
    result=[]
    for i in ids:
        d=LIVE[i]; a=ACTIVE.get(i); f=FILES.get(i)
        result.append(dict(d,offset=a['offset'] if a else d['size'] if f else 0,ready=bool(f)))
    return result


class Handler(BaseHTTPRequestHandler):
    def setup(self):
        super().setup(); self.connection.settimeout(90)
    def log_message(self,*args): pass
    @property
    def role(self): return 'pc' if self.client_address[0]=='127.0.0.1' else 'phone'
    def headers_for(self,code,kind,length,extra=None):
        self.send_response(code); self.send_header('Content-Type',kind); self.send_header('Content-Length',str(length))
        self.send_header('Cache-Control','no-store'); self.send_header('X-Content-Type-Options','nosniff'); self.send_header('Referrer-Policy','no-referrer'); self.send_header('X-Frame-Options','DENY')
        self.send_header('Content-Security-Policy',"default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; img-src 'self' data:; media-src 'self'; connect-src 'self'; base-uri 'none'; frame-ancestors 'none'; form-action 'none'")
        for k,v in (extra or {}).items(): self.send_header(k,v)
        self.end_headers()
    def send_data(self,code,data,kind='application/json; charset=utf-8'):
        self.headers_for(code,kind,len(data)); self.wfile.write(data)
    def reply(self,data,code=200): self.send_data(code,json.dumps(data,ensure_ascii=True).encode())
    def body(self,limit):
        try: n=int(self.headers.get('Content-Length','-1'))
        except ValueError: raise Problem(400,'Invalid body length')
        if not 0<=n<=limit or self.headers.get('Transfer-Encoding'): raise Problem(413,'Invalid or oversized request')
        data=self.rfile.read(n)
        if len(data)!=n: raise Problem(400,'Incomplete request')
        return data
    def obj(self):
        try:
            o=json.loads(self.body(65536)); assert isinstance(o,dict); return o
        except (ValueError,AssertionError): raise Problem(400,'Invalid JSON')
    def dispatch(self,method):
        try:
            if self.headers.get('Host','') not in HOSTS: raise Problem(403,'Invalid host')
            origin=self.headers.get('Origin')
            if origin and origin!='http://'+self.headers['Host']: raise Problem(403,'Invalid origin')
            u=urlsplit(self.path); p=u.path; q=parse_qs(u.query)
            if method=='GET' and p=='/':
                # Only a browser connecting through the loopback listener gets
                # the current session key automatically. Remote clients pair via QR.
                local = self.role=='pc' and self.headers['Host'].split(':',1)[0] in ('127.0.0.1','localhost')
                bootstrap = TOKEN if local else ''
                return self.send_data(200,HTML.replace('__RELAY_LOCAL_KEY__',bootstrap).encode(),'text/html; charset=utf-8')
            token=self.headers.get('Authorization','').removeprefix('Bearer ')
            if method=='GET' and p.startswith(('/file/','/zip','/live/')): token=q.get('key',[''])[0]
            if not secrets.compare_digest(token.encode(),TOKEN.encode()): raise Problem(401,'Pair using the link shown on the PC')
            if method=='GET' and p=='/api/state':
                with LOCK:
                    SEEN[self.role]=time.monotonic()
                    return self.reply({'peer':time.monotonic()-SEEN.get('phone' if self.role=='pc' else 'pc',-1e9)<8,'role':self.role,'live':live_state(),'files':list(FILES.values())[::-1],'notes':NOTES,'url':PHONE_URL if self.role=='pc' else '', 'qr':qr_svg(PHONE_URL) if self.role=='pc' and PHONE_URL else '', 'folder':str(ROOT) if self.role=='pc' else '', 'version':VERSION})
            if method=='POST' and p=='/api/start':
                o=self.obj(); name=safe_name(o.get('name','file')); size=o.get('size'); relative=str(o.get('relative',''))[:500]
                if type(size)!=int or not 0<=size<=MAX_FILE: raise Problem(400,'File limit is 100 GiB')
                with LOCK:
                    reserved=sum(x['size']-x['offset'] for x in ACTIVE.values())
                    if shutil.disk_usage(ROOT).free < size+reserved+16*1024**2: raise Problem(507,'Not enough disk space')
                    if len(ACTIVE)>=128: raise Problem(429,'Too many unfinished transfers')
                    i=secrets.token_hex(16); (PARTIAL/(i+'.part')).touch(exist_ok=False)
                    ACTIVE[i]={'id':i,'name':name,'size':size,'offset':0,'from':self.role,'relative':relative}
                    LIVE[i]={'id':i,'name':name,'size':size,'from':self.role,'sent':0,'status':'waiting','rate':0}
                    CHANGED.notify_all()
                return self.reply({'id':i,'offset':0})
            if p.startswith('/api/upload/'):
                i=p.rsplit('/',1)[-1]
                data=self.body(CHUNK) if method=='PUT' else None
                with LOCK:
                    f=ACTIVE.get(i)
                    completed=FILES.get(i)
                    if completed and completed['from']==self.role:
                        if method=='POST': return self.reply(completed)
                        if method=='GET': return self.reply({'offset':completed['size']})
                    if not f or f['from']!=self.role: raise Problem(404,'Upload no longer exists')
                    part=PARTIAL/(i+'.part')
                    if method=='GET': return self.reply({'offset':f['offset']})
                    if method=='DELETE':
                        part.unlink(missing_ok=True); del ACTIVE[i]; LIVE[i]['cancelled']=True; CHANGED.notify_all(); return self.reply({'ok':True})
                    if method=='PUT':
                        try: offset=int(q.get('offset',['-1'])[0])
                        except ValueError: raise Problem(400,'Invalid offset')
                        if offset!=f['offset']: return self.reply({'offset':f['offset']},409)
                        if f['offset']+len(data)>f['size'] or (not data and f['size']): raise Problem(400,'Invalid chunk size')
                        with part.open('r+b') as out: out.seek(offset); out.write(data); out.truncate(offset+len(data))
                        f['offset']+=len(data); CHANGED.notify_all(); return self.reply({'offset':f['offset']})
                    if method=='POST':
                        if f['offset']!=f['size']: raise Problem(409,'Upload incomplete')
                        dest=unique_path(folder(self.role),f['name']); part.replace(dest)
                        record={k:v for k,v in f.items() if k!='offset'}; record.update(stored=dest.name,time=time.time()); FILES[i]=record
                        try: save()
                        except OSError: FILES.pop(i,None); dest.replace(part); raise
                        del ACTIVE[i]; CHANGED.notify_all(); return self.reply(record)
            if method=='POST' and p=='/api/note':
                t=self.obj().get('text','')
                if not isinstance(t,str) or not t.strip() or len(t)>16000: raise Problem(400,'Enter up to 16,000 characters')
                with LOCK: NOTES.insert(0,{'text':t,'from':self.role,'time':time.time()}); del NOTES[200:]; save()
                return self.reply({'ok':True})
            if method=='POST' and p=='/api/open' and self.role=='pc':
                if os.name=='nt': os.startfile(str(ROOT))
                else: subprocess.Popen(['open' if __import__('sys').platform=='darwin' else 'xdg-open',str(ROOT)])
                return self.reply({'ok':True})
            if method=='GET' and p.startswith('/live/'):
                return self.live_stream(p.rsplit('/',1)[-1])
            if method=='GET' and p.startswith('/file/'):
                with LOCK: f=FILES.get(p.rsplit('/',1)[-1])
                if not f or not file_path(f).is_file(): raise Problem(404,'File is missing')
                mime=mimetypes.guess_type(f['name'])[0] or 'application/octet-stream'
                inline=q.get('preview',[''])[0]=='1' and mime in ('image/png','image/jpeg','image/gif','image/webp','audio/mpeg','audio/flac','audio/wav','audio/ogg','video/mp4','video/webm')
                return self.stream(file_path(f),f['name'],mime if inline else 'application/octet-stream',inline)
            if method=='GET' and p=='/zip':
                with LOCK: fs=[f for f in FILES.values() if f['from']!=self.role and file_path(f).is_file()]
                if not fs: raise Problem(404,'No received files')
                if shutil.disk_usage(ROOT).free < sum(f['size'] for f in fs)+16*1024**2: raise Problem(507,'Not enough disk space for ZIP')
                with tempfile.TemporaryDirectory(dir=ROOT) as d:
                    z=Path(d)/'received.zip'
                    with zipfile.ZipFile(z,'w',compression=zipfile.ZIP_STORED,allowZip64=True) as out:
                        for f in fs: out.write(file_path(f),f['stored'])
                    return self.stream(z,'Relay-received.zip','application/zip',False)
            raise Problem(404,'Not found')
        except Problem as e: self.reply({'error':e.message},e.status)
        except (BrokenPipeError,ConnectionResetError,TimeoutError): pass
        except OSError: self.reply({'error':'Storage or network error. Check free space and permissions.'},500)
    def live_stream(self,i):
        # Open/close each partial-file read under the lock so Windows can rename
        # the staging file atomically when the sender commits it.
        with CHANGED:
            d=LIVE.get(i)
            if not d or d['from']!='pc' or self.role!='phone' or d.get('cancelled'):
                raise Problem(404,'Transfer is no longer available')
            if d['status']=='receiving': raise Problem(409,'Already receiving this file')
            size=d['size']; start=0; end=size-1; code=200
            extra={'Accept-Ranges':'bytes','Content-Disposition':"attachment; filename*=UTF-8''"+quote(d['name'],safe='')}
            r=self.headers.get('Range')
            if r:
                m=re.fullmatch(r'bytes=(\d*)-(\d*)',r)
                if m and (m[1] or m[2]) and size:
                    if m[1]: start=int(m[1]); end=min(end,int(m[2])) if m[2] else end
                    else: start=max(0,size-int(m[2]))
                    if 0<=start<=end: code=206
                if code!=206: self.headers_for(416,'application/octet-stream',0,{'Content-Range':f'bytes */{size}'}); return
                extra['Content-Range']=f'bytes {start}-{end}/{size}'
            d.update(status='receiving',sent=start,rate=0)
        pos=start; tick=time.monotonic(); previous=pos; deadline=tick+120; ok=False
        try:
            self.headers_for(code,'application/octet-stream',end-start+1,extra)
            while True:
                with CHANGED:
                    if d.get('cancelled'): break
                    completed=FILES.get(i); active=ACTIVE.get(i)
                    if not completed and not active: break
                    if pos>end and (completed or size>0): ok=True; break
                    available=size if completed else min(active['offset'],max(0,size-1))
                    n=min(256*1024,end-pos+1,available-pos)
                    if n<=0:
                        if time.monotonic()>=deadline: break
                        CHANGED.wait(timeout=.5); continue
                    path=file_path(completed) if completed else PARTIAL/(i+'.part')
                    with path.open('rb') as src: src.seek(pos); data=src.read(n)
                    if len(data)!=n: break
                self.wfile.write(data); pos+=len(data); now=time.monotonic(); deadline=now+120
                with LOCK:
                    d['sent']=pos
                    if now-tick>=.4:
                        d['rate']=int((pos-previous)/(now-tick)); tick=now; previous=pos
            if ok: self.wfile.flush()
        except (OSError,Problem): ok=False
        finally:
            with CHANGED:
                d.update(status='sent' if ok and start==0 and pos==size else 'partial' if ok else 'interrupted',rate=0); CHANGED.notify_all()
            self.close_connection=True

    def stream(self,path,name,mime,inline):
        with path.open('rb') as f:
            size=os.fstat(f.fileno()).st_size; start=0; end=size-1; code=200
            extra={'Accept-Ranges':'bytes','Content-Disposition':('inline' if inline else 'attachment')+"; filename*=UTF-8''"+quote(name,safe='')}
            r=self.headers.get('Range')
            if r:
                m=re.fullmatch(r'bytes=(\d*)-(\d*)',r)
                if m and (m[1] or m[2]) and size:
                    if m[1]: start=int(m[1]); end=min(end,int(m[2])) if m[2] else end
                    else: start=max(0,size-int(m[2]))
                    if 0<=start<=end: code=206
                if code!=206: self.headers_for(416,mime,0,{'Content-Range':f'bytes */{size}'}); return
                extra['Content-Range']=f'bytes {start}-{end}/{size}'
            left=end-start+1; self.headers_for(code,mime,left,extra); f.seek(start)
            while left:
                b=f.read(min(left,256*1024))
                if not b: break
                self.wfile.write(b); left-=len(b)
    def do_GET(self): self.dispatch('GET')
    def do_POST(self): self.dispatch('POST')
    def do_PUT(self): self.dispatch('PUT')
    def do_DELETE(self): self.dispatch('DELETE')

HTML=r'''<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><meta name="color-scheme" content="dark"><title>Relay — Local transfer</title><style>
*{box-sizing:border-box}body{margin:0;background:#000;color:#f5f5f5;font-family:system-ui,-apple-system,"Segoe UI",sans-serif;font-size:15px;line-height:1.5}main{max-width:1080px;margin:auto;padding:24px 24px 56px}header,.line,.actions{display:flex;align-items:center;gap:12px;flex-wrap:wrap}header{justify-content:space-between;border-bottom:1px solid #252525;padding-bottom:20px}.brand{font-size:26px;font-weight:850;letter-spacing:-1.5px;display:flex;align-items:center;gap:8px}.brand svg{width:28px;height:28px}.muted,small{color:#a5a5a5}.tag{border:1px solid #303030;border-radius:50px;padding:6px 12px;font-size:12px;font-weight:700}.online{color:#a6e8c2}.hero{padding:38px 0 26px}.eyebrow{text-transform:uppercase;letter-spacing:2px;font-size:11px;color:#a5a5a5;font-weight:750}h1{font-size:clamp(36px,7vw,68px);line-height:1;letter-spacing:-.065em;margin:12px 0;font-weight:850}h2{font-size:23px;letter-spacing:-.7px;margin:0 0 8px;font-weight:800}p{margin:6px 0 16px}.grid{display:grid;grid-template-columns:1fr 1fr;gap:16px}.panel{border:1px solid #292929;border-radius:22px;background:#090909;padding:22px;min-width:0}.wide{grid-column:1/-1}.pair{display:flex;gap:22px;align-items:center;flex-wrap:wrap}.qr{width:152px;height:152px;background:white;border-radius:12px;padding:5px;flex:none}.qr svg{width:100%;height:100%}.grow{flex:1;min-width:0}.url{font:13px ui-monospace,monospace;overflow-wrap:anywhere;color:#ddd}button,a.btn{font:inherit;font-size:13px;font-weight:750;border-radius:12px;border:1px solid #333;background:#151515;color:#eee;padding:10px 14px;text-decoration:none;cursor:pointer;display:inline-flex;align-items:center;gap:7px;transition:background .15s,transform .15s}button:hover,a.btn:hover{background:#282828}button:active,a.btn:active{transform:scale(.98)}button:focus-visible,a:focus-visible,textarea:focus-visible,input:focus-visible{outline:2px solid white;outline-offset:3px}button.primary{background:#f6f6f6;color:#070707;border-color:#fff}button:disabled{opacity:.4;cursor:default}.drop{border:1px dashed #444;border-radius:16px;padding:26px 12px;text-align:center;margin:16px 0;background:#101010}.drop.over{border-color:#fff;background:#202020}.drop svg,.headicon{width:26px;height:26px;stroke:currentColor;fill:none;stroke-width:1.7}.drop p{margin:4px}.entry{border-top:1px solid #262626;padding:13px 0;overflow-wrap:anywhere}.entry:last-child{padding-bottom:0}.entry .line{justify-content:space-between}.name{font-weight:750;overflow-wrap:anywhere}.meta{font-size:12px;color:#aaa}.bar{height:5px;background:#252525;border-radius:8px;overflow:hidden;margin:9px 0}.bar i{display:block;height:100%;background:#fff;transition:width .15s}.error{color:#ffaaaa}.empty{color:#888;padding:18px 0}textarea,input[type=password]{width:100%;background:#111;border:1px solid #353535;color:#fff;border-radius:12px;padding:13px;font:inherit}textarea{resize:vertical;min-height:84px}.note{white-space:pre-wrap;overflow-wrap:anywhere}.preview{max-width:100%;max-height:240px;margin-top:10px;border-radius:10px}audio{width:100%}footer{margin-top:24px;color:#858585;font-size:12px}.hide,[hidden]{display:none!important}#toast{position:fixed;bottom:20px;left:50%;transform:translateX(-50%);background:#eaeaea;color:#080808;padding:12px 18px;border-radius:12px;font-weight:700;max-width:90vw;z-index:10;box-shadow:0 4px 30px #000}.tabs{display:flex;gap:8px;margin:12px 0}.tabs button[aria-pressed=true]{background:#fff;color:#000}.search{width:100%;padding:10px;background:#111;border:1px solid #333;border-radius:10px;color:#fff;font:inherit;margin-bottom:6px}@media(max-width:680px){main{padding:18px 14px 40px}.grid{grid-template-columns:1fr}.panel{padding:17px;border-radius:18px}.hero{padding:30px 0 20px}.pair{gap:14px}.qr{width:118px;height:118px}}@media(prefers-reduced-motion:reduce){*{transition:none!important}}
</style></head><body><main><header><div class="brand"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M3 7h18l-4-4m4 14H3l4 4M3 7l4 4m14 6-4-4"/></svg>relay.</div><span class="tag" id="status" role="status">Connecting</span></header><section class="hero"><div class="eyebrow">Local transfer / 01</div><h1>Files in motion.</h1><p class="muted">Keep your internet running. Move files directly between your devices.</p></section><section class="panel" id="login" hidden><h2>Pair this device</h2><p class="muted">Open the pairing link or enter the key from your PC.</p><input id="key" type="password" autocomplete="off" placeholder="Pairing key"><button class="primary" id="connect" style="margin-top:10px">Connect</button></section><div class="grid" id="app" hidden><section class="panel wide" id="pair" hidden><div class="pair"><div class="qr" id="qr"></div><div class="grow"><div class="eyebrow">Connect your phone</div><h2>Scan &amp; share</h2><p class="url" id="url"></p><div class="actions"><button id="copyurl">Copy link</button><button id="openfolder">Open save folder</button></div><small id="folder"></small></div></div></section><section class="panel"><svg class="headicon" viewBox="0 0 24 24"><path d="M12 16V3m-5 5 5-5 5 5M4 16v5h16v-5"/></svg><h2>Send files</h2><p class="muted" id="sendlabel">Choose what to share.</p><div class="drop" id="drop"><svg viewBox="0 0 24 24"><rect x="3" y="3" width="18" height="18" rx="4"/><path d="M12 7v10M7 12h10"/></svg><p><b>Drop files here</b></p><small>or select files below</small></div><div class="actions"><button class="primary" id="choose">Choose files</button><button id="choosefolder">Choose folder</button></div><input id="files" type="file" multiple hidden><input id="dirs" type="file" webkitdirectory multiple hidden><div id="queue"></div></section><section class="panel"><svg class="headicon" viewBox="0 0 24 24"><path d="M12 3v13m-5-5 5 5 5-5M4 16v5h16v-5"/></svg><h2>Receive files</h2><p class="muted">Files shared with this device appear here.</p><div id="autoarea" hidden><button id="auto" aria-pressed="true">Auto receive: on</button><p class="meta">Allow automatic downloads in your browser if prompted. Keep this page open.</p></div><div class="eyebrow" style="margin-top:14px">Live transfers · both directions</div><div id="live" aria-live="off"></div><div class="tabs"><button id="in" aria-pressed="true">Received</button><button id="out" aria-pressed="false">Sent</button></div><input class="search" id="search" placeholder="Search files" aria-label="Search files"><a class="btn" id="zip" hidden>Download received ZIP</a><div id="history"></div></section><section class="panel wide"><h2>Text &amp; clipboard</h2><p class="muted">Share links, messages and snippets.</p><textarea id="note" maxlength="16000" placeholder="Paste something here…"></textarea><button class="primary" id="sendnote">Send text</button><div id="notes"></div></section></div><footer>Relay · Local HTTP, trusted network only · Keep USB tethering enabled · No cloud service</footer></main><div id="toast" role="status" hidden></div><script>
'use strict';const $=id=>document.getElementById(id), chunk=4194304;let key='',state=null,tab='in',jobs=[],running=false,polling=false,signature='',notesSig='',toastTimer;const localKey='__RELAY_LOCAL_KEY__';key=localKey||location.hash.slice(1);try{key=key||sessionStorage.getItem('relayKey')||'';if(key)sessionStorage.setItem('relayKey',key);if(location.hash)history.replaceState(null,'',location.pathname)}catch(e){}function toast(t){$('toast').textContent=t;$('toast').hidden=false;clearTimeout(toastTimer);toastTimer=setTimeout(()=>$('toast').hidden=true,4000)}function el(tag,text,cls){const x=document.createElement(tag);if(text!==undefined)x.textContent=text;if(cls)x.className=cls;return x}function btn(t,fn){const x=el('button',t);x.onclick=fn;return x}function size(n){let i=0;while(n>=1024&&i<4){n/=1024;i++}return n.toFixed(i?1:0)+' '+['B','KiB','MiB','GiB','TiB'][i]}async function api(path,method='GET',body){const h={Authorization:'Bearer '+key};if(body!==undefined&&!(body instanceof Blob)){h['Content-Type']='application/json';body=JSON.stringify(body)}const r=await fetch(path,{method,headers:h,body,cache:'no-store'});const d=await r.json();if(!r.ok&&r.status!==409){const e=new Error(d.error||'Request failed');e.status=r.status;throw e}if(r.status===409&&d.offset===undefined)throw new Error(d.error||'Conflict');return d}function link(f,preview=false){return '/file/'+f.id+'?key='+encodeURIComponent(key)+(preview?'&preview=1':'')}async function copy(t){try{if(navigator.clipboard){await navigator.clipboard.writeText(t);toast('Copied');return}}catch(e){}const a=el('textarea');a.value=t;document.body.append(a);a.select();let ok=false;try{ok=document.execCommand('copy')}catch(e){}a.remove();if(ok)toast('Copied');else window.prompt('Copy this text:',t)}
const tried=new Set();let lastAuto=0,auto=true;try{auto=sessionStorage.getItem('relayAuto')!=='off'}catch(e){}function liveLink(f){return '/live/'+f.id+'?key='+encodeURIComponent(key)}function receive(f){tried.add(f.id);lastAuto=Date.now();const a=el('a');a.href=liveLink(f);a.download=f.name;document.body.append(a);a.click();a.remove()}function renderLive(){const pc=state.role==='pc',all=state.live||[];$('autoarea').hidden=pc;$('auto').textContent='Auto receive: '+(auto?'on':'off');$('auto').setAttribute('aria-pressed',String(auto));$('live').replaceChildren();const recent=all.filter(f=>f.from==='pc'&&f.status==='sent').slice(-3);const visible=all.filter(f=>!f.cancelled&&(f.from==='pc'?f.status!=='sent'||recent.includes(f):!f.ready));if(!visible.length)$('live').append(el('div','No active transfers.','empty'));for(const f of visible){const row=el('div',undefined,'entry'),out=f.from===state.role;let bytes=f.from==='pc'?f.sent:f.offset;let message=f.from==='pc'?(f.status==='receiving'?(pc?'Sending to phone':'Receiving'):(f.status==='sent'?'Delivered to phone browser':f.status==='interrupted'||f.status==='partial'?'Interrupted — retry':tried.has(f.id)&&!pc?'Waiting for browser download':'Waiting for phone')):(out?'Sending':'Receiving on PC');if(f.from==='pc'&&f.status==='receiving'&&f.sent>=f.offset&&!f.ready)message='Waiting for sender data';row.append(el('div',f.name,'name'),el('div',message+' · '+size(bytes)+' / '+size(f.size)+(f.rate?' · '+size(f.rate)+'/s · '+Math.ceil(Math.max(0,f.size-bytes)/f.rate)+'s left':''),'meta'));const bar=el('div',undefined,'bar'),fill=el('i');fill.style.width=(f.size?Math.min(100,bytes/f.size*100):f.ready?100:0)+'%';bar.append(fill);row.append(bar);if(!pc&&f.from==='pc'&&!['receiving','sent'].includes(f.status))row.append(btn('Receive now',()=>receive(f)));$('live').append(row)}if(!pc&&auto&&!all.some(f=>f.from==='pc'&&f.status==='receiving')&&Date.now()-lastAuto>1800){const next=all.find(f=>f.from==='pc'&&!f.cancelled&&f.status==='waiting'&&!tried.has(f.id));if(next)receive(next)}}$('auto').onclick=()=>{auto=!auto;try{sessionStorage.setItem('relayAuto',auto?'on':'off')}catch(e){}if(auto&&state){const f=state.live.find(x=>x.from==='pc'&&!x.cancelled&&x.status==='waiting');if(f)receive(f)}if(state)renderLive()};
function render(){if(!state)return;renderLive();const pc=state.role==='pc';$('pair').hidden=!pc;$('sendlabel').textContent=pc?'Send from PC to phone.':'Send from phone to PC.';$('url').textContent=state.url;$('folder').textContent=state.folder;if(pc&&state.qr&&$('qr').dataset.url!==state.url){$('qr').innerHTML=state.qr;$('qr').dataset.url=state.url}const fs=state.files.filter(f=>(f.from===state.role)===(tab==='out')&&f.name.toLowerCase().includes($('search').value.toLowerCase()));$('zip').hidden=tab!=='in'||!state.files.some(f=>f.from!==state.role);$('zip').href='/zip?key='+encodeURIComponent(key);const sig=JSON.stringify([tab,fs]);if(sig!==signature){signature=sig;$('history').replaceChildren();if(!fs.length)$('history').append(el('div','No files here yet.','empty'));for(const f of fs){const row=el('div',undefined,'entry');row.append(el('div',f.name,'name'),el('div',size(f.size)+' · '+new Date(f.time*1000).toLocaleString()+(f.relative?' · '+f.relative:''),'meta'));const a=el('a','Download','btn');a.href=link(f);a.download=f.name;const actions=el('div',undefined,'actions');actions.append(a);const ext=f.name.split('.').pop().toLowerCase();const tag=/^(png|jpe?g|gif|webp)$/.test(ext)?'img':/^(mp3|flac|wav|ogg)$/.test(ext)?'audio':/^(mp4|webm)$/.test(ext)?'video':'';if(tag)actions.append(btn('Preview',()=>{const old=row.querySelector('.preview');if(old){old.remove();return}const x=el(tag,undefined,'preview');x.src=link(f,true);if(tag!=='img')x.controls=true;else x.alt=f.name;row.append(x)}));row.append(actions);$('history').append(row)}}const ns=JSON.stringify(state.notes);if(ns!==notesSig){notesSig=ns;$('notes').replaceChildren();for(const n of state.notes){const row=el('div',undefined,'entry');row.append(el('div',(n.from===state.role?'You':'Other device')+' · '+new Date(n.time*1000).toLocaleString(),'meta'),el('div',n.text,'note'),btn('Copy',()=>copy(n.text)));$('notes').append(row)}}}
async function refresh(){if(polling||!key)return;polling=true;try{state=await api('/api/state');$('login').hidden=true;$('app').hidden=false;$('status').textContent=state.peer?'Other device online':'Local server online';$('status').className='tag online';render()}catch(e){$('status').textContent='Disconnected';$('status').className='tag';if(e.status===401){if(localKey){location.reload();return}$('login').hidden=false;$('app').hidden=true;$('status').textContent='Pairing required'}}finally{polling=false}}$('connect').onclick=()=>{key=$('key').value.trim();try{sessionStorage.setItem('relayKey',key)}catch(e){}signature='';notesSig='';refresh()};$('copyurl').onclick=()=>copy(state.url);$('openfolder').onclick=()=>api('/api/open','POST').catch(e=>toast(e.message));$('in').onclick=()=>switchTab('in');$('out').onclick=()=>switchTab('out');function switchTab(t){tab=t;$('in').setAttribute('aria-pressed',t==='in');$('out').setAttribute('aria-pressed',t==='out');render()}$('search').oninput=render;$('choose').onclick=()=>$('files').click();$('choosefolder').onclick=()=>$('dirs').click();for(const id of ['files','dirs'])$(id).onchange=e=>{add(e.target.files);e.target.value=''};const drop=$('drop');drop.ondragover=e=>{e.preventDefault();drop.classList.add('over')};drop.ondragleave=()=>drop.classList.remove('over');drop.ondrop=e=>{e.preventDefault();drop.classList.remove('over');add(e.dataTransfer.files)};$('sendnote').onclick=async()=>{try{await api('/api/note','POST',{text:$('note').value});$('note').value='';refresh();toast('Text sent')}catch(e){toast(e.message)}};
function add(files){for(const f of files){const j={file:f,offset:0,status:'Queued',pause:false,cancel:false};jobs.push(j);draw(j)}pump()}function draw(j){if(!j.row){j.row=el('div',undefined,'entry');j.label=el('div',j.file.name,'name');j.meta=el('div','','meta');const bar=el('div',undefined,'bar');j.fill=el('i');bar.append(j.fill);j.toggle=btn('Pause',()=>{j.pause=!j.pause;j.status=j.pause?'Paused':'Queued';draw(j);pump()});j.stop=btn('Cancel',async()=>{j.cancel=true;j.status='Cancelled';draw(j);if(j.id&&!j.busy)try{await api('/api/upload/'+j.id,'DELETE')}catch(e){toast('Cleanup pending until server restart')}});j.retry=btn('Retry',()=>{j.pause=false;j.status='Queued';draw(j);pump()});const a=el('div',undefined,'actions');a.append(j.toggle,j.stop,j.retry);j.row.append(j.label,j.meta,bar,a);$('queue').append(j.row)}const done=j.status==='Sent'||j.cancel;j.fill.style.width=(j.file.size?j.offset/j.file.size*100:j.status==='Sent'?100:0)+'%';j.meta.textContent=(state&&state.role==='pc'?(j.status==='Sending'?'Preparing on PC':j.status==='Sent'?'Ready / see live transfer':j.status):j.status)+' · '+size(j.offset)+' / '+size(j.file.size)+(j.rate&&j.status==='Sending'?' · '+size(j.rate)+'/s · '+Math.ceil((j.file.size-j.offset)/j.rate)+'s left':'');j.toggle.textContent=j.pause?'Resume':'Pause';j.toggle.hidden=done||j.status.startsWith('Error');j.stop.hidden=done;j.retry.hidden=!j.status.startsWith('Error')}
async function pump(){if(running)return;running=true;try{for(const j of jobs){if(j.pause||j.cancel||j.status!=='Queued')continue;j.busy=true;try{j.status='Sending';draw(j);if(!j.id){const d=await api('/api/start','POST',{name:j.file.name,size:j.file.size,relative:j.file.webkitRelativePath||''});j.id=d.id}else{try{j.offset=(await api('/api/upload/'+j.id)).offset}catch(e){if(e.status===404){j.id=null;j.offset=0;j.status='Queued';continue}throw e}}while(j.offset<j.file.size&&!j.pause&&!j.cancel){const before=j.offset,t=performance.now();const d=await api('/api/upload/'+j.id+'?offset='+before,'PUT',j.file.slice(before,before+chunk));j.offset=d.offset;j.rate=Math.max(0,j.offset-before)/Math.max(.001,(performance.now()-t)/1000);draw(j)}if(!j.pause&&!j.cancel){await api('/api/upload/'+j.id,'POST');j.status='Sent';refresh()}else if(j.pause&&!j.cancel)j.status='Paused'}catch(e){if(!j.cancel)j.status='Error: '+e.message}finally{j.busy=false;if(j.cancel&&j.id)try{await api('/api/upload/'+j.id,'DELETE')}catch(e){}draw(j)}}}finally{running=false;if(jobs.some(j=>!j.pause&&!j.cancel&&j.status==='Queued'))pump()}}if(key)refresh();else $('login').hidden=false;setInterval(refresh,700);window.addEventListener('beforeunload',e=>{if(jobs.some(j=>!j.cancel&&j.status!=='Sent')){e.preventDefault();e.returnValue=''}});
</script></body></html>'''


def main():
    global PHONE_URL,HOSTS
    p=argparse.ArgumentParser(description=__doc__); p.add_argument('--ip'); p.add_argument('--port',type=int,default=8765); p.add_argument('--folder',type=Path,default=Path.home()/'Downloads'/'Relay'); p.add_argument('--no-browser',action='store_true'); args=p.parse_args()
    if not 1024<=args.port<=65535: p.error('Port must be 1024–65535')
    ip=args.ip or detect_ip()
    try:
        a=ipaddress.IPv4Address(ip)
        if not (a.is_private or a.is_loopback) or a.is_unspecified or a.is_multicast: raise ValueError()
    except ValueError: p.error('Choose a private IPv4 address of your PC')
    local=f'http://127.0.0.1:{args.port}/'; PHONE_URL=f'http://{ip}:{args.port}/#{TOKEN}'
    HOSTS={f'{x}:{args.port}' for x in ('127.0.0.1','localhost',ip)}
    servers=[]
    try:
        for addr in dict.fromkeys(('127.0.0.1',ip)): servers.append(ThreadingHTTPServer((addr,args.port),Handler))
    except OSError as e:
        for s in servers: s.server_close()
        p.exit(1,f'Could not start Relay: {e}. Try another --port or --ip.\n')
    try: initialize(args.folder)
    except OSError as e:
        for s in servers: s.server_close()
        p.exit(1,f'Cannot initialize storage: {e}\n')
    for s in servers: threading.Thread(target=s.serve_forever,daemon=True).start()
    print(f'\nRelay {VERSION}\nPC: {local}\nPhone: {PHONE_URL}\nFiles: {ROOT}\nKeep tethering enabled. Allow Python on the trusted tether network only if firewall prompts. Ctrl+C to stop.',flush=True)
    if ip=='127.0.0.1': print('No tether address detected. Enable tethering and restart, or use --ip with the PC USB adapter address.',flush=True)
    if not args.no_browser: webbrowser.open(local)
    try:
        while True: time.sleep(1)
    except KeyboardInterrupt: pass
    finally:
        for s in servers: s.shutdown(); s.server_close()
        shutil.rmtree(PARTIAL,ignore_errors=True)

if __name__=='__main__': main()
