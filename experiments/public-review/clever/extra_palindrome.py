"""Retry untouched original specifications affected by missing List.Palindrome."""
from pathlib import Path
import argparse,subprocess,json,os,sys
import scan

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive',type=Path,required=True)
    parser.add_argument('--lean',default=os.environ.get('SA_LEAN','lean'))
    parser.add_argument('--mathlib',type=Path,required=True)
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--from-run',type=Path,default=Path(__file__).resolve().parent/'run01')
    args=parser.parse_args()
    out=args.out.resolve();out.mkdir(parents=True,exist_ok=False)
    env=scan.environment(args.mathlib)
    chunks,_=scan.extract(args.archive)
    missing=json.loads((args.from_run/'inventory.json').read_text(encoding='utf8'))['excluded']
    chunks={k:chunks[k] for k,msg in missing.items() if 'List.Palindrome' in msg}
    palraw=(args.mathlib/'Mathlib/Data/List/Palindrome.lean').read_text(encoding='utf8')
    scan.IMPORTS+='import Mathlib.Data.List.Induction\n\n'+palraw.split('import Mathlib.Data.List.Induction',1)[1]+'\n\n'
    src,excluded=scan.compile_good(chunks,out,args.lean,env)
    (out/'inventory.json').write_text(json.dumps(dict(eligible=list(chunks),excluded=excluded),ensure_ascii=False,indent=2),encoding='utf8')
    module=out/'CleverPalindrome.lean';module.write_text(src,encoding='utf8')
    cmd=[sys.executable,'-m','smt_route.audit','--lean',args.lean,'--file',str(module),'--timeout','300','--out',str(out/'audit')]
    for k in chunks:cmd.extend(['--decl',k])
    subprocess.run(cmd,env=env,check=True)
if __name__=='__main__':main()
