"""Compile and recheck the two generated Logos rule proofs, one kernel per module."""
from pathlib import Path as P
import concurrent.futures as cf, subprocess as sp, os, tempfile, shutil, sys, resource
root=P(__file__).resolve().parent
L=P(sys.argv[1]).resolve()
os.chdir(root)
targets=['Cpc.Proofs.Rules.String_periodic','Cpc.Proofs.Rules.String_residual']
support='Cpc.Proofs.RuleSupport.'
modules=targets+[support+'StringPeriodic',support+'StringResidualWords']+[
    support+'StringResidual.'+k for k in ["Regex","Image","Exclude","Basic","Move","Runs","Closed","Border","Deletion","Accepted"]]
env={**os.environ,'LEAN_NUM_THREADS':'1'}
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
resource.setrlimit(resource.RLIMIT_STACK,(128<<20,resource.getrlimit(resource.RLIMIT_STACK)[1]))
assert '4.36.0' in sp.check_output(['lean','--version'],text=True)
with tempfile.TemporaryDirectory(dir=root) as tmp:
    path=P(tmp)
    for d in (L,L/'verification'):
        base=d/'.lake/build/lib/lean'
        for sub in ('Cpc','Logos'):
            for f in (base/sub).rglob('*'):
                if f.is_file():
                    g=path/f.relative_to(base)
                    g.parent.mkdir(exist_ok=True,parents=True)
                    if g.exists():continue
                    try:g.hardlink_to(f)
                    except OSError:shutil.copyfile(f,g)
    deps=sorted((L/'verification/.lake/packages').glob('*/.lake/build/lib/lean'))
    env['LEAN_PATH']=os.pathsep.join(str(x.resolve()) for x in [path,*deps])
    audit=sp.check_output(['lean','-o',str(path/'Audit.olean'),'Audit.lean'],text=True,env=env)
    print(audit,flush=True)
    for name in ('cmd_step_string_periodic_properties','cmd_step_string_residual_properties','string_extensions_sound'):
        if f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in audit:
            raise RuntimeError('Unexpected dependencies: '+name)
    def replay(mod):
        r=sp.run(['leanchecker','-v',mod],text=True,capture_output=True,env=env,timeout=240)
        if r.returncode or r.stdout.strip()!='replaying '+mod:
            raise RuntimeError((mod,r.returncode,r.stdout,r.stderr))
        return 'PASS '+mod
    with cf.ThreadPoolExecutor(max_workers=4) as pool:
        for result in pool.map(replay,modules+['Audit']):print(result,flush=True)
    print('15/15 modules replayed from imports')
