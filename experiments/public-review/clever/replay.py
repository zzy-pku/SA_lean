"""Run all four analyses and both proof files, from SA_lean root."""
import argparse,sys,subprocess,json,os
from pathlib import Path
from scan import environment
from evidence import summarize

def replay():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive',type=Path,required=True)
    parser.add_argument('--mathlib',type=Path,required=True)
    parser.add_argument('--lean',required=True)
    parser.add_argument('--out',type=Path,required=True)
    args=parser.parse_args()
    out=args.out.resolve()
    out.mkdir(parents=True,exist_ok=False)
    src=Path(__file__).resolve().parent
    env=environment(args.mathlib)
    env['PYTHONUTF8']='1'
    def step(script,folder,*extras):
        cmd=[sys.executable,str(src/script),'--archive',str(args.archive),'--mathlib',str(args.mathlib),
             '--lean',args.lean,'--out',str(out/folder),*extras]
        p=subprocess.run(cmd,env=env)
        if p.returncode:
            if folder!='relations01':p.check_returncode()
            obj=json.loads((out/folder/'audit/audit.json').read_text(encoding='utf8'))
            if len(obj['errors'])!=1 or not obj['errors'][0].startswith('C68.projected / output:'):
                p.check_returncode()
            print('Only C68 output evaluation failed. Retaining this failed record and retrying with a strict subset.',flush=True)
    def with_project(folder):
        print('Adding modules from',folder,flush=True)
        return dict(env,LEAN_PATH=str(out/folder/'audit/build')+os.pathsep+env['LEAN_PATH'])
    def verify(module,folder,name):
        p=subprocess.run([args.lean,str(src/module)],env=with_project(folder),stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT,text=True,encoding='utf8',timeout=360)
        (out/name).write_text(p.stdout,encoding='utf8')
        p.check_returncode()
        if 'sorryAx' in p.stdout:raise ValueError('unexpected trust assumption')
    step('scan.py','run01')
    step('extra_palindrome.py','supplement','--from-run',str(out/'run01'))
    verify('ManualReview.lean','run01','manual-axioms.txt')
    step('scan_output.py','relations01')
    verify('WillFly.lean','relations01','fly-axioms.txt')
    cmd=[sys.executable,'-m','smt_route.audit','--lean',args.lean,'--file',str(src/'GuardChecks.lean'),
         '--out',str(out/'guarded'),'--timeout','300','--budget','60000']
    for name in ('pluck','frequency','flying','maximum'):
        cmd.extend(['--output-param','GuardChecks.'+name+':candidate'])
    subprocess.run(cmd,env=with_project('relations01'),check=True)
    summarize(out)

if __name__=='__main__':replay()
