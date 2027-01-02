"""Check the saved verification evidence without running any Lean code."""
from pathlib import Path as P
import hashlib, re, json, ast, os
if not __debug__:raise SystemExit('Use Python with assertions enabled')
os.chdir(P(__file__).resolve().parent)
def sha(path):return hashlib.sha256(P(path).read_bytes()).hexdigest()
def lines(p):return P(p).read_text().splitlines()
assert sha('SOURCES.sha256')=='9962ce83b818aa50ce382638a37d3da8527f5d78d39a4a19c91f7ad0ce529981'
manifest={name:h for h,name in (l.split() for l in lines('SOURCES.sha256'))}
assert len(manifest)==65 and lines('manifest.log')==[n+': OK' for n in manifest]
built=[l.split()[2] for l in lines('build.log')+lines('resume.log') if l.startswith('PASS ')]
assert sorted(built)==sorted(P(p).stem for p in manifest)
assert 'Built 65 of 65 missing []' in lines('resume.log')
assert ('source manifest SHA256 '+sha('SOURCES.sha256')) in lines('build.log')
allowed={'propext','Classical.choice','Quot.sound'}
assert len(lines('axioms.txt'))==62
for l in lines('axioms.txt'):assert set(l.split('[')[-1][:-1].split(', '))<=allowed
print('Release manifest, 65 compiled modules, 62 axiom reports OK')
roots=set(lines('roots.txt'))
pub=set(lines('paper.txt'))
assert len(roots)==16 and len(pub)==11 and pub<=roots
assert roots-pub=={'PublicationAudit.'+n for n in ('T16','W16','excess16','common','published_bounds')}
found,axs=map(ast.literal_eval,lines('inspect.log'))
assert set(found)==roots and axs==sorted(allowed)
ex=lines('export.log')
assert P('export.err').stat().st_size==0
for f in ('build.py','SOURCES.sha256','roots.txt'):
    assert sha(f)+'  '+f in ex
assert '15f6055e299ad5b89345e533cc2192f4cc00f659' in ex
assert '0df444a360eaa60ab8c11dca51a86af692955474' in ex
assert lines('proof.sha256')[0] in ex
raw=lines('proof.sha256')[0].split()[0]
print('11 paper theorems and 5 audit theorems present. Only standard axioms.')
assert json.loads(P('proof.json').read_text())==dict(export_file_path='proof.ndjson',num_threads=2,stack_size_bytes=67108864,permitted_axioms=['propext','Classical.choice','Quot.sound'],unpermitted_axiom_hard_error=True,nat_extension=True,string_extension=True)
for t,cmd,h in [('nano','nanoda_bin proof.json','5c34d6124b19dfd23c7d0377b520893cf8adec5c23fa0c809dde9e38eb201ffe'),('leche','con-leche --verified --jobs=2 --progress=60s proof.ndjson','4f427da707e247bb9fc63e67ec92fdde3dd73a172d3945af84bec56485324f06')]:
    start,done=lines(t+'.start'),lines(t+'.done')
    assert start[3].strip()==cmd and t+' exit=0' in done
    assert start[4].split()[0]==h
    for r in start,done:assert raw+'  proof.ndjson' in r
    assert sha('proof.json')+'  proof.json' in start
    assert sha(t+'.log')+'  '+t+'.log' in done
    print(t,'exit 0, hashes confirmed, elapsed seconds',int(done[1])-int(start[1]))
match=re.search(r'^con-leche: accepted (\d+) declarations \(--verified\)$',P('leche.log').read_text(),re.M)
assert match and int(match[1])>0
print('con-leche accepted',match[1],'declarations. These are saved records.')
