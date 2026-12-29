"""Rebuild the eight local modules against the pinned, already built dependencies."""
import hashlib,json,os,pathlib,re,subprocess,sys,time
P=pathlib.Path
modules="Budget Board Filling Upper Lower Result Cost Contracts".split()
def digest(p): return hashlib.sha256(P(p).read_bytes()).hexdigest()
def run(cmd, capture=False):
    print("+",*cmd,flush=True)
    t=time.monotonic()
    r=subprocess.run(cmd,stdout=subprocess.PIPE if capture else None,text=True)
    if capture: print(r.stdout,flush=True)
    print("exit",r.returncode,"elapsed",round(time.monotonic()-t,3),flush=True)
    r.check_returncode()
    return r.stdout
def audit(output,names):
    allowed={"propext","Classical.choice","Quot.sound"}
    if not names: raise ValueError("no targets")
    for name in names:
        found=re.findall("'"+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",output)
        if len(found)!=1: raise ValueError("missing or duplicate report "+name)
        if not {x.strip() for x in found[0].split(',') if x.strip()}<=allowed: raise ValueError("extra axiom "+name)
if __name__=="__main__":
    os.environ['LEAN_NUM_THREADS']='1'
    assert not sys.flags.optimize
    assert {p.stem for p in P('.').glob('*.lean')}==set(modules)
    out=P('.lake/build/lib/lean')
    assert not out.exists(), "use a fresh checkout"
    out.mkdir(parents=True)
    for p in json.loads(P('lake-manifest.json').read_text())['packages']:
        dep=P('.lake/packages')/p['name']
        pin=subprocess.check_output(['git','-C',dep,'rev-parse','HEAD'],text=True).strip()
        assert pin==p['rev']
        print(p['name'],pin)
    run(['lean','--version'])
    checks=['import Contracts']
    targets=[]
    for mod in modules:
        src=P(mod+'.lean')
        print(src,digest(src))
        for line in src.read_text().splitlines():
            m=re.match(r'^(theorem|lemma|def|abbrev|structure|inductive) (\S+)',line)
            if not m: continue
            name=('Cross282.Cost.' if mod=='Cost' else 'Cross282.')+m[2]
            if m[1] in ('theorem','lemma'):
                checks+=['#check @'+name,'#print axioms '+name]
                targets.append(name)
            else: checks+=['#print '+name]
        run(['lean','-j1','-DwarningAsError=true','-o',str(out/(mod+'.olean')),str(src)])
    checks+=['example : Cross282.MainClaim := Cross282.main_result','example : Cross282.BoardClaim := Cross282.board_maximum']
    test=P('.lake/Verification.lean')
    test.write_text('\n'.join(checks)+'\n')
    audit(run(['lean','-j1','-DwarningAsError=true',str(test)],True),targets)
    print("axiom checks",len(targets))
    for mod in modules: run(['leanchecker','-v',mod])
