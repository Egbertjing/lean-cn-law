from pathlib import Path
import subprocess as sp,os,hashlib,json,re,tempfile
os.chdir(Path(__file__).parent)
for f,h in json.loads(Path('upstream.json').read_text()).items():
 b=Path(f).read_bytes()
 assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h
def build(out):
 env=dict(os.environ,LEAN_PATH=str(out.resolve()))
 for f in ['Fixed','CnLaw/Kernel/Basic','CnLaw/Kernel/Interpretation','CnLaw/Semantics/CivilCommercial/Succession/Basic','CnLaw/Semantics/CivilCommercial/GeneralProvisions/CivilTimeLimits','CnLaw/Semantics/CivilCommercial/Succession/LegacyAcceptance','Days','Fields','Observation','Impact','Review']:
  print(f,flush=True)
  target=out/(f+'.olean')
  target.parent.mkdir(exist_ok=True,parents=True)
  sp.run(['lean','-o',str(target),f+'.lean'],env=env,check=True)
 return env

if not __debug__: raise RuntimeError("Enable assertions")
print(sp.check_output(['lean','--version'],text=True))
with tempfile.TemporaryDirectory(dir='.') as tmp:
 out=Path(tmp).resolve()
 env=build(out)
 names=[]
 for mod in ['Fixed','Days','Fields','Observation','Impact','Review']:
  src=Path(mod+'.lean').read_text('utf8')
  assert not re.search(r'\b(sorry|axiom|admit|native_decide|maxRecDepth)\b',src)
  th=re.findall(r'^theorem (\w+)',src,re.M)
  print(mod,len(th),'theorems')
  names.extend(mod+'.'+name for name in th)
 audit='import Review\n'+''.join('#print axioms '+name+'\n' for name in names)
 log=sp.run(['lean','--stdin'],input=audit,env=env,encoding='utf8',stdout=sp.PIPE,check=True).stdout
 print(log)
 reports=re.findall(r"'([.\w]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",log)
 assert sorted(names)==sorted(n for n,a in reports)
 for n,a in reports:assert not a or set(a.split(', ')) <= {'propext','Quot.sound','Classical.choice'}
 rows=json.loads(sp.check_output(['lean','Checks.lean'],env=env,encoding='utf8'))
 from itertools import product
 assert len(rows)==924
 counts=[[0]*6 for k in range(3)]
 for (k,q,w,n),row in zip(product(range(3),(120,140),(False,True),range(77)),rows,strict=True):
  def model(start):
   def check(d):
    return 0 if d>start+60 else 1 if d==start+60 else 2
   a,b=check(q),check(76) if k!=2 else 4
   state=a if b in (0,4) else b
   return [a,b],(0 if k==1 and b==2 else (state if state<2 else 2 if w else 3))
  u,a=model(0)
  v,b=model(n)
  def flags(s):return [s,int(s==3),int(s==1),[0,2,1,1][s]]
  assert row==u+v+[a,b,a,b]+u+[a]+flags(a)+flags(b),(k,q,w,n,row)
  assert (a!=b)==[n>=16,n==16,n>=q-60][k]
  assert (u!=v and a==b)==(k==1 and n>16)
  for j,flag in enumerate([u!=v,a!=b,u!=v and a==b,b==1,b==2,b==3]):counts[k][j]+=flag
 assert counts==[[244,244,0,4,120,120],[244,4,240,4,0,0],[34,34,0,2,16,16]]
 print('stage, outcome, absorbed, pending, participating, join',counts)
 print('PASS 924 rows,',len(names),'research theorems audited')
