"""Expose non-recursive CLEVER postconditions as relations and check
equivalence to the original spec by Lean proof before running SA Lean.
"""
from pathlib import Path
import json,re,sys,subprocess,argparse,os
from scan import extract, environment, IMPORTS, REV

def expose(k,block):
    source=block.split('\n',1)[1].rsplit('\n',1)[0]
    original=re.sub(r'--[^\n]*','',source)
    m=re.fullmatch(r'def\s+problem_spec\s*(\(\s*(impl(?:ementation)?)\s*:\s*([^()]*?)\))\s*((?:\([^()]*\)\s*)+)\s*:=\s*(.*)',original.strip(),re.S)
    if not m:return None,'signature'
    implbinder,fn,ty,binders,body=m.groups()
    parts=[x.strip() for x in ty.split('→')]
    if not all(re.fullmatch(r'(?:(?:List|Array)\s+)?(?:Bool|Nat|Int)',x) for x in parts):
        return None,'type'
    names=' '.join(re.findall(r'\(\s*([\w ]+)\s*:',binders)).split()
    tail=re.search(r'∃\s+result\s*,\s*'+fn+r'\s+([\w\s]+?)\s*=\s*result\s*∧\s*spec\s+result\s*$',body)
    if not tail or tail[1].split()!=names or len(names)+1!=len(parts):
        return None,'wrapper shape'
    if re.search(r'\b'+fn+r'\b',body[:tail.start()]):
        return None,'additional reference to implementation'
    args=' '.join(names)
    ns=k.split('.')[0]
    rel=f"""namespace {ns}
{source}
def projected {binders.strip()} (candidate : {parts[-1]}) : Prop :=
{body[:tail.start()].strip()}
spec candidate
theorem projection_ok {implbinder} {binders.strip()} :
    problem_spec {fn} {args} ↔ projected {args} ({fn} {args}) := by
  constructor
  · rintro ⟨_, rfl, ok⟩
    exact ok
  · intro ok
    exact ⟨_, rfl, ok⟩
#print axioms projection_ok
end {ns}"""
    return rel,None

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive',type=Path,required=True)
    parser.add_argument('--lean',default=os.environ.get('SA_LEAN','lean'))
    parser.add_argument('--mathlib',type=Path,required=True)
    parser.add_argument('--out',type=Path,required=True)
    args=parser.parse_args()
    out=args.out.resolve();out.mkdir(parents=True,exist_ok=False)
    env=environment(args.mathlib)
    chunks,meta=extract(args.archive)
    skipped={}
    active={}
    for k in sorted(meta,key=lambda k:meta[k]['problem']):
        block,because=expose(k,chunks[k])
        if because:skipped[k]=because
        else:active[k]=block
    print('compatible signature and wrapper',len(active),flush=True)
    palindrome=args.mathlib/'Mathlib/Data/List/Palindrome.lean'
    palraw=palindrome.read_text(encoding='utf8')
    head=IMPORTS+'import Mathlib.Data.List.Induction\n\n'+palraw.split('import Mathlib.Data.List.Induction',1)[1]+'\n\n'
    head+='\n\n'.join(v for k,v in chunks.items() if k.startswith('fibonacci_') or k in {'collatz_reachable','digit_sum'})+'\n\n'
    # Preflight the exact same evaluator on each relation. No evaluation on
    # failed modules. Only checked, decidable declarations are retained.
    engine=Path('smt_route/Ambiguity.lean').read_text(encoding='utf8').removeprefix('import Lean\n')
    budget=60000
    for step in range(5):
        pre=head+engine+'\n'
        code=head
        owners={}
        for k,block in active.items():
            decl=k.replace('problem_spec','projected')
            line=pre.count('\n')+1
            block2=block+f'\n#check sa_ambiguity% {decl} "candidate" {budget} "preflight"\n\n'
            pre+=block2
            code+=block+'\n\n'
            for i in range(line,line+block2.count('\n')):owners[i]=k
        (out/f'preflight-{step}.lean').write_text(pre,encoding='utf8')
        p=subprocess.run([args.lean,'--stdin'],input=pre,env=env,text=True,encoding='utf8',stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=360)
        (out/f'preflight-{step}.log').write_text(p.stdout,encoding='utf8')
        if p.returncode==0:
            if 'sorryAx' in p.stdout: raise ValueError('unexpected trust assumption')
            break
        bad={}
        for pos,msg in re.findall(r'^<stdin>:(\d+):\d+: error[^:]*:(.*)',p.stdout,re.M):
            if int(pos) not in owners: raise RuntimeError(p.stdout[:1700])
            bad.setdefault(owners[int(pos)],msg.strip())
        if not bad:raise RuntimeError(p.stdout[:1700])
        print('Excluded',len(bad),flush=True)
        for k,why in bad.items():skipped[k]=why;active.pop(k)
    else: raise RuntimeError('unresolved diagnostic')
    if not active: raise ValueError('no executable input')
    path=out/'CleverRelations.lean';path.write_text(code,encoding='utf8')
    (out/'inventory.json').write_text(json.dumps({'revision':REV,'eligible':list(active),'skipped':skipped},ensure_ascii=False,indent=2),encoding='utf8')
    print('Active',list(active),flush=True)
    cmd=[sys.executable,'-m','smt_route.audit','--lean',args.lean,'--file',str(path),'--out',str(out/'audit'),'--budget',str(budget),'--timeout','300']
    for k in active:
        decl=k.replace('problem_spec','projected')
        cmd.extend(['--decl',decl,'--output-param',decl+':candidate'])
    p=subprocess.run(cmd,env=env)
    data=json.loads((out/'audit/audit.json').read_text(encoding='utf8'))
    for row in data['definitions']:
        r=row['ambiguity']
        print(row['declaration'],r['status'],r['stats'],r.get('witness'))
    return p.returncode
if __name__=='__main__':
    sys.exit(main())
