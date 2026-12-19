from pathlib import Path
import subprocess as sp,sys,hashlib,os,json,re,tempfile,time
os.chdir(Path(__file__).parent)
assert __debug__
rev='9b29779c489af25eb7f2b63954aea8f85642162c'
print('v9',rev,sp.check_output(['lean','--version'],text=True),flush=True)
files=json.loads(Path('upstream.json').read_text())
for f,h in files.items():
 b=Path(f).read_bytes()
 assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h,f
def build(out):
 env=dict(os.environ,LEAN_PATH=str(out.resolve()))
 for f in [*files,'Observation.lean']:
  if not f.endswith('.lean'):continue
  t=out/Path(f).with_suffix('.olean')
  t.parent.mkdir(exist_ok=True,parents=True)
  print(f,flush=True)
  sp.run(['lean','-o',str(t),f],check=True,env=env)
 return env

from itertools import product
assert __debug__
start=time.monotonic()
for f in ['Fee.lean','Checks.lean','Observation.lean','verify.py','upstream.json']:
 print(f,hashlib.sha256(Path(f).read_bytes()).hexdigest())
with tempfile.TemporaryDirectory(dir='.') as tmp:
 out=Path(tmp).resolve()
 env=build(out)
 sp.run(['lean','-o',str(out/'Fee.olean'),'Fee.lean'],env=env,check=True)
 names=[]
 for mod in ['Fee','Observation']:
  src=Path(mod+'.lean').read_text('utf8')
  assert not re.search(r'\b(sorry|axiom|admit|native_decide|maxRecDepth)\b',src)
  th=re.findall(r'^theorem (\w+)',src,re.M)
  print(mod,len(th),'theorems')
  names.extend(mod+'.'+name for name in th)
 audit='import Fee\n'+''.join('#print axioms '+n+'\n' for n in names)
 log=sp.run(['lean','--stdin'],input=audit,env=env,encoding='utf8',stdout=sp.PIPE,check=True).stdout
 print(log)
 reports=re.findall(r"'([.\w]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",log)
 assert sorted(names)==sorted(n for n,a in reports)
 for n,a in reports:assert not a or set(a.split(', ')) <= {'propext','Quot.sound','Classical.choice'}
 check=sp.run(['lean','--run','Checks.lean'],env=env,encoding='utf8',stdout=sp.PIPE)
 if check.returncode:print(check.stdout[:1500]);check.check_returncode()
 lines=check.stdout.splitlines()
 g=list(product(range(3),repeat=4))
 assert json.loads(lines[0])==[max(row) for row in g]
 counts=[0]*4
 for ((b,v,e,o),(u,d,c,r),m),line in zip(product(g,g,[None,0,1,100]),lines[1:],strict=True):
  def model(auth):
   illegal=max(b,2-auth,2-o)
   refund=min(illegal,c,r)
   return [illegal,min(illegal,u,d),refund,m+1 if refund==2 and m else 0]
  a=model(v)
  z=model(max(v,e))
  assert json.loads(line)==a+z,(line,a,z)
  assert all(j<=i for i,j in zip(a,z))
  for i in range(4):counts[i]+=a[i]!=z[i]
 assert len(lines)==26245
 print('PASS 81 breach combinations; 26244 reduced rows; differences illegal, defense, refund, amount',counts)
 print('elapsed seconds',round(time.monotonic()-start,2))
