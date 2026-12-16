"""Compile exactly the 65 supplied source modules, using a fresh module directory.
Expects Lean 4.33.1 on PATH, Mathlib and its dependencies on LEAN_PATH.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
import re,os,time,subprocess as sp,datetime as dt,hashlib
def stamp():return dt.datetime.now(dt.timezone.utc).isoformat(timespec='seconds')
base=Path(__file__).resolve().parent
files={f.stem:f for f in (base/'src').glob('*.lean')}
assert len(files)==65 and not list((base/'src').glob('*.olean'))
expected={k:v for v,k in (l.split() for l in (base/'SOURCES.sha256').read_text().splitlines())}
assert expected=={str(f.relative_to(base)):hashlib.sha256(f.read_bytes()).hexdigest() for f in files.values()}
print('start',stamp(),flush=True)
print('source manifest SHA256',hashlib.sha256((base/'SOURCES.sha256').read_bytes()).hexdigest(),flush=True)
version=sp.check_output(['lean','--version'],text=True).strip()
print(version,flush=True)
assert '4.33.1,' in version
out=base/'fresh'
out.mkdir()
logs=base/'logs'
logs.mkdir()
env=os.environ.copy()
old=os.environ['LEAN_PATH']
env['LEAN_PATH']=str(out)+os.pathsep+old
for folder in old.split(os.pathsep):
    assert not any((Path(folder)/(m+'.olean')).exists() for m in files)
todo={}
for m,f in files.items():
    deps=set(re.findall(r'^import (\w+)',f.read_text(),re.M))-{'Mathlib','Std'}
    assert deps<=files.keys()
    todo[m]=deps
def build(name):
    start=time.monotonic()
    print('START',stamp(),name,flush=True)
    path=logs/(name+'.log')
    with path.open('w') as stream:
        status=sp.run(['lean','-j2','-DwarningAsError=true','-Dexponentiation.threshold=1024','-R',str(base/'src'),'-o',str(out/(name+'.olean')),str(files[name])],env=env,stdout=stream,stderr=sp.STDOUT).returncode
    s=path.read_text()
    ok=status==0 and (out/(name+'.olean')).is_file() and not any(w in s for w in ('sorryAx','native_decide','error:', 'warning:'))
    print('PASS' if ok else 'FAIL',stamp(),name,round(time.monotonic()-start,1),status,flush=True)
    if not ok:print(s[-1200:],flush=True)
    return ok
done=set()
jobs={}
with ThreadPoolExecutor(9) as pool:
    while todo or jobs:
        for m in sorted(todo,key=lambda k:-files[k].stat().st_size):
            if len(jobs)>=9:break
            if todo[m]<=done:
                jobs[pool.submit(build,m)]=m
                del todo[m]
        if not jobs:break
        for f in wait(jobs,return_when=FIRST_COMPLETED).done:
            name=jobs.pop(f)
            if f.result():done.add(name)
print('Built',len(done),'of',len(files),'missing',sorted(files.keys()-done),flush=True)
assert len(done)==65
reports=[]
for name in sorted(files):
    for line in (logs/(name+'.log')).read_text().splitlines():
        if 'depends on axioms:' in line:
            assert set(line.split('[')[1].strip(']').split(', '))<={'propext','Quot.sound','Classical.choice'},line
            reports.append(line)
for name in ['Audit','SeedAudit']:
    assert (logs/(name+'.log')).read_text().count('depends on axioms:')==({'Audit':15,'SeedAudit':2}[name])
(base/'axioms.txt').write_text('\n'.join(reports)+'\n')
print('Axiom reports',len(reports),'standard axioms only',stamp(),flush=True)
