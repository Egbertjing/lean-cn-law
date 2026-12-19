from pathlib import Path
import tempfile, os, re, subprocess as sp, hashlib, json
os.chdir(Path(__file__).parent)
def digest(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()
files = json.loads(Path('sources.json').read_text(encoding='utf8'))
for name, record in files.items():
    if digest(Path(name)) != record['sha256']:
        raise RuntimeError(name)
print(sp.check_output(['lean','--version'],text=True), flush=True)
with tempfile.TemporaryDirectory(dir='.') as tmp:
    out = Path(tmp).resolve()
    env = dict(os.environ, LEAN_PATH=str(out))
    seen = set()
    def build(mod):
        if mod in seen:
            return
        f = Path(mod.replace('.','/')+'.lean')
        assert f.as_posix() in files, f
        for dep in re.findall(r'^(?:public )?import ([.\w]+)', f.read_text(encoding='utf8'),re.M):
            if dep not in {'Std','Init','Lean'}:
                build(dep)
        target = out / f.with_suffix('.olean')
        target.parent.mkdir(exist_ok=True,parents=True)
        print(mod,flush=True)
        sp.run(['lean','-o',str(target),str(f)],check=True,env=env)
        seen.add(mod)
    for mod in ['Runs','Observation','Recount','Evidence','Migration','AdaptiveCases','AdaptiveDays','Fault','Pricing','Align']:
        build(mod)
    audit = Path('Audit.lean').read_text(encoding='utf8')
    result = sp.run(['lean','Audit.lean'],env=env,encoding='utf8',stdout=sp.PIPE,check=True)
    names = re.findall(r'^#print axioms ([.\w]+)',audit,re.M)
    reports = re.findall(r"'([.\w]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",result.stdout)
    assert sorted(names)==sorted(n for n,a in reports)
    for n,a in reports:
        if a and not set(a.split(', ')) <= {'propext','Quot.sound','Classical.choice'}:
            raise RuntimeError((n,a))
    from crosscheck import check
    lean_counts=json.loads(sp.check_output(['lean','--run','Recount.lean'],env=env,encoding='utf8'))
    expected=check()
    if lean_counts!=expected:
        raise RuntimeError((lean_counts,expected))
    print("Lean and Python counts agree",lean_counts)
    from crosscheck import losses
    measured=json.loads(sp.check_output(['lean','LossChecks.lean'],env=env,encoding='utf8'))
    expected=losses()
    if measured!=expected:
        raise RuntimeError((measured,expected))
    print("Erasure checks agree",measured)
    import appendix
    import adaptive
    adaptive.checks(env,appendix.checks(env))
    import joint
    joint.checks(env)
    print(result.stdout)
    print('PASS',len(seen),'modules,',len(names),'audited theorems')
