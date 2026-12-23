"""bench.py [-n REPEATS] [-t TASK,...] [-a ARM,...]: how many tries a model needs until a small program passes its tests.

Arms: rust, odin, and help (Odin with rules/odin.md in the prompt and `odin-lint -explain` after the compiler's errors).
Uses the `claude` command, so it costs quota: 12 tasks in 3 arms were $0.21 with Haiku 5.5. The programs are compiled
and run in bwrap, with no network and no sight of the home folder. Results go to build/bench/. selftest.py checks the
harness without a model.
"""
import json,os,re,shutil,subprocess,time,uuid,argparse
from concurrent.futures import ThreadPoolExecutor
from tasks import T
O=os.path.dirname(os.path.dirname(os.path.abspath(__file__))); B=O+'/build/bench'
said=lambda *c:os.path.realpath(subprocess.run(c,capture_output=True,text=True,check=True).stdout.strip())
ODIN=said('odin','root'); RUST=said('rustc','--print','sysroot')
TRIES=6; LIMIT=5000
SYS='You write small command line programs in {}. You have no tools and only the standard library that comes with the compiler ({}). Answer with the complete program in one code block and nothing else.'
VER={'rust':('Rust','rustc 1.94, edition 2021, one file, no crates'),'odin':('Odin','dev-2026-12, one file in `package main`, `core:` and `base:` only')}
def box(d,args,inp=b'',t=10):
    c=['bwrap','--unshare-all','--die-with-parent','--new-session','--clearenv','--setenv','PATH','/usr/bin','--setenv','HOME','/w','--setenv','ODIN_ROOT',ODIN,
       '--ro-bind','/usr','/usr','--symlink','usr/lib','/lib','--symlink','usr/lib','/lib64','--symlink','usr/bin','/bin',
       '--proc','/proc','--dev','/dev','--tmpfs','/tmp','--ro-bind',ODIN,ODIN,'--ro-bind',RUST,RUST,'--bind',d,'/w','--chdir','/w',
       'prlimit','--data=4000000000','--fsize=200000000','--core=0','--']+args
    try: r=subprocess.run(c,input=inp,capture_output=True,timeout=t); return r.returncode,r.stdout,r.stderr
    except subprocess.TimeoutExpired: return 'timeout',b'',b''
txt=lambda b:b.decode('utf8','replace')
def cut(s): return s if len(s)<=LIMIT else s[:LIMIT]+'\n[cut]'
def check(d,lang,code,task,helped):
    """'' when all tests pass, else (stage, message for the model)"""
    src='main.rs' if lang=='rust' else 'main.odin'; open(f'{d}/{src}','w').write(code)
    if os.path.exists(f'{d}/prog'): os.unlink(f'{d}/prog')
    cmd=[RUST+'/bin/rustc','--edition=2021','-g','-o','prog',src] if lang=='rust' else [ODIN+'/odin','build',src,'-file','-debug','-out:prog']
    rc,o,e=box(d,cmd,t=60)
    if rc=='timeout': raise RuntimeError('compiler timeout')
    if rc or not os.path.exists(f'{d}/prog'):
        m=txt(o+e)
        if lang=='rust' and not re.search(r'^error',m,re.M) or lang!='rust' and 'Error' not in m: raise RuntimeError('compiler did not run: '+m[:500])
        out='It does not compile:\n'+cut(m)
        if helped:
            h=subprocess.run([O+'/build/odin-lint','-explain'],input=m.replace('/w/',d+'/'),capture_output=True,text=True,timeout=20,env={**os.environ,'ODIN_ROOT':ODIN}).stdout
            if h.strip(): out+='\n\nFrom odin-lint -explain, for the Odin errors above:\n'+cut(h.replace(d+'/','/w/'))
        return 'compile',out
    for i,(inp,want) in enumerate(T[task][1]):
        rc,o,e=box(d,['./prog'],inp.encode()); got=txt(o)
        if got!=want or rc=='timeout' or rc>=101: # the tasks name no exit status, so only a panic or a signal counts
            return ('wrong' if got!=want else 'crash'),f'It compiles, but a test fails.\nInput:\n{inp!r}\nExpected output:\n{want!r}\nOutput:\n{cut(got)!r}\nExit status: {rc}\nStandard error:\n{cut(txt(e))}'
    return '',''
def ask(d,sysp,prompt,sid,first):
    c=['claude','-p','--model','claude-haiku-5-5','--tools','','--setting-sources','','--strict-mcp-config','--disable-slash-commands','--output-format','json','--system-prompt',sysp]
    for k in range(3):
        s=sid if not first else str(uuid.uuid4())
        r=subprocess.run(c+(['--session-id',s] if first else ['--resume',s]),input=prompt,capture_output=True,text=True,cwd=d,timeout=600)
        try:
            j=json.loads(r.stdout)
            if not j.get('is_error'): return j
        except ValueError: pass
        if not first: break   # a second go could leave the failed turn in the conversation
        time.sleep(5)
    raise RuntimeError('claude: '+(r.stdout+r.stderr)[:400])
def run(job):
    task,arm,n=job; lang='rust' if arm=='rust' else 'odin'; d=f'{OUT}/{task}-{arm}-{n}'; os.makedirs(d+'/w'); os.makedirs(d+'/c')
    r=dict(task=task,arm=arm,n=n,stages=[],cost=0,out_tokens=0,passed=False); t0=time.time()
    sysp=SYS.format(*VER[lang])
    if arm=='help': sysp+='\n\n'+re.sub(r'\A---.*?---\n','',open(O+'/rules/odin.md').read(),flags=re.S)
    p=f'Write this program in {VER[lang][0]}.\n\n{T[task][0]}'; sid=None
    try:
        for k in range(TRIES):
            j=ask(d+'/c',sysp,p,sid,k==0); sid=j['session_id']; r['cost']+=j['total_cost_usd']; r['out_tokens']+=j['usage']['output_tokens']
            m=re.findall(r'```[a-zA-Z]*\n(.*?)```',j['result'],re.S); code=max(m,key=len) if m else j['result']
            open(f'{d}/try{k+1}.txt','w').write(code)
            s,p=check(d+'/w',lang,code,task,arm=='help'); r['stages'].append(s or 'pass'); open(f'{d}/reply{k+1}.txt','w').write(p)
            if not s: r['passed']=True; break
            p+='\n\nFix it. Answer with the complete program again.'
    except Exception as e: r['error']=repr(e)
    # the conversation that --resume needed
    shutil.rmtree(os.path.expanduser('~/.claude/projects/')+re.sub('[^A-Za-z0-9]','-',d+'/c'),ignore_errors=True)
    r['secs']=round(time.time()-t0,1); json.dump(r,open(d+'/result.json','w')); print(task,arm,n,r['stages'],r.get('error',''),flush=True); return r
if __name__=='__main__':
    a=argparse.ArgumentParser(); a.add_argument('-n',type=int,default=1); a.add_argument('-t',default=','.join(T)); a.add_argument('-a',default='rust,odin,help'); a.add_argument('-o',default='run-'+time.strftime('%H%M%S')); a=a.parse_args()
    OUT=f'{B}/{a.o}'; os.makedirs(OUT)
    jobs=[(t,x,n) for n in range(a.n) for t in a.t.split(',') for x in a.a.split(',')]
    with ThreadPoolExecutor(6) as ex: R=list(ex.map(run,jobs))
    json.dump(R,open(OUT+'/all.json','w'),indent=1)
    for x in a.a.split(','):
        q=[r for r in R if r['arm']==x and 'error' not in r]; tr=[len(r['stages']) if r['passed'] else TRIES+1 for r in q]
        print(f"{x:5} runs {len(q)} passed {sum(r['passed'] for r in q)} first-try {sum(t==1 for t in tr)} tries {sum(len(r['stages']) for r in q)} compile-fails {sum(r['stages'].count('compile') for r in q)} test-fails {sum(r['stages'].count('wrong')+r['stages'].count('crash') for r in q)} out-tokens {sum(r['out_tokens'] for r in q)} cost ${sum(r['cost'] for r in q):.3f}")
