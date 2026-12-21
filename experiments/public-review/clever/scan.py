"""Scan all 161 CLEVER problem_spec declarations, without accepting failed compilations.
Run from SA_lean root; --out must be a fresh directory. No external code downloads.
"""
import argparse,hashlib,os,sys,re,json,subprocess
from pathlib import Path
from zipfile import ZipFile
from collections import Counter

REV='8348039a7ff7730a126d761e71d0439735eeb3e2'
DIGEST='0817e3bb6eb42ea529ba2d77978ddb041663ec3e2101334783c70a533ecfc632'
IMPORTS="""import Lean
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Rotate
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Floor.Ring
import Std.Data.HashMap
"""
def extract(archive):
    with ZipFile(archive) as z:
        files = sorted((x.split("/",1)[1],x) for x in z.namelist() if x.endswith("/Imports/AllImports.lean") or ("/lean4/human_eval/problem_" in x and x.endswith(".lean")))
        if len(files)!=162 or sum(z.getinfo(x).file_size for _,x in files)>16_000_000:
            raise ValueError('unexpected ZIP layout')
        h=hashlib.sha256()
        source={}
        for path,x in files:
            b=z.read(x)
            h.update(path.encode()+b'\0'+hashlib.sha256(b).digest())
            source[path]=b.decode('utf-8')
        if h.hexdigest()!=DIGEST: raise ValueError('unexpected source digest')
    lib=source.pop('src/lean4/Imports/AllImports.lean')
    chunks={}
    for part in lib.split('-- start_def helper_definitions\n')[1:]:
        block=part.split('-- end_def helper_definitions',1)[0].strip()
        name=re.search(r'(?m)^(?:partial )?(?:def|inductive) +(\w+)',block)[1]
        chunks[name]=block
    # balanced_paren_non_computable is an extra declaration outside a delimited block.
    if 'balanced_paren_non_computable' not in chunks and not any('def balanced_paren_non_computable' in v for v in chunks.values()):
        i=lib.index('def balanced_paren_non_computable')
        chunks['balanced_paren_non_computable']=lib[i:lib.index('\n--',i)].strip()
    meta={}
    for path,s in source.items():
        n=int(re.search(r'problem_(\d+)\.lean',path)[1])
        header,t=s.split('-- start_def problem_spec\n',1)
        body=t.split('-- end_def problem_spec',1)[0].strip()
        if not body.startswith('def problem_spec'): raise ValueError(path)
        loc=header.count('\n')+2
        decl=f'C{n}.problem_spec'
        meta[decl]={'problem':n,'path':path,'from':loc,'to':loc+body.count('\n'),'sha256':hashlib.sha256(body.encode()).hexdigest(),'or_subset':'∨' in re.sub(r'--.*','',body)}
        chunks[decl]=f'namespace C{n}\n{body}\nend C{n}'
    for k,s in chunks.items():
        if re.search(r'\b(?:unsafe|sorry|axiom|admit|run_meta|run_tac|elab|macro|theorem|term_elab|syntax|namespace_decl|initialize|attribute)\b|#\w+',s):
            raise ValueError(f'Unsafe command or placeholder in {k}')
    return chunks,meta

def assemble(chunks):
    src=IMPORTS
    owners={}
    for k,s in chunks.items():
        line=src.count('\n')+1
        owners.update(dict.fromkeys(range(line,line+1+s.count('\n')),k))
        src+=s+'\n\n'
    return src,owners

def environment(mathlib):
    env=os.environ.copy()
    d=mathlib.resolve()
    env['LEAN_PATH']=os.pathsep.join(str(p/'.lake/build/lib/lean') for p in [d,*sorted((d/'.lake/packages').glob('*/'))])
    env.setdefault('LEAN_NUM_THREADS','2')
    return env

def compile_good(chunks,out,lean,env):
    excluded={}
    for i in range(10):
        src,owners=assemble(chunks)
        proc=subprocess.run([lean,'--stdin'],input=src,text=True,encoding='utf8',stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=env,timeout=270)
        (out/f'compile-{i}.log').write_text(proc.stdout,encoding='utf8')
        if proc.returncode==0: return src,excluded
        bad={}
        for pos,msg in re.findall(r'^<stdin>:(\d+):\d+: error[^:]*:(.*)',proc.stdout,re.M):
            if int(pos) in owners: bad.setdefault(owners[int(pos)],msg.strip())
            else: raise RuntimeError(proc.stdout[:500])
        print('Failed declarations',len(bad),list(bad)[:8],flush=True)
        if not bad: raise RuntimeError(proc.stdout[:500])
        # Some diagnostics can cascade. Remove failed helpers first, then retry the
        # untouched task declarations in a separate compilation.
        helpers={k:v for k,v in bad.items() if not k.endswith('.problem_spec')}
        for k,v in (helpers or bad).items(): excluded[k]=v; chunks.pop(k)
    raise RuntimeError('Failed to isolate a compilable subset')

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive',type=Path,required=True)
    parser.add_argument('--lean',default=os.environ.get('SA_LEAN','lean'))
    parser.add_argument('--mathlib',type=Path,required=True)
    parser.add_argument('--out',type=Path,required=True)
    args=parser.parse_args()
    out=args.out.resolve(); out.mkdir(parents=True,exist_ok=False)
    env=environment(args.mathlib)
    chunks,meta=extract(args.archive)
    src,excluded=compile_good(chunks,out,args.lean,env)
    selected=sorted((k for k in chunks if k in meta),key=lambda k:meta[k]['problem'])
    manifest={'revision':REV,'inputs':len(meta),'compiled':len(selected),'excluded':excluded,'metadata':meta}
    (out/'inventory.json').write_text(json.dumps(manifest,ensure_ascii=False,indent=2),encoding='utf8')
    module=out/'CleverAll.lean';module.write_text(src,encoding='utf8')
    print('Compiled',len(selected),'old ∨ subset',sum(meta[k]['or_subset'] for k in selected),flush=True)
    cmd=[sys.executable,'-m','smt_route.audit','--lean',args.lean,'--file',str(module),'--timeout','300','--out',str(out/'audit')]
    for k in selected: cmd.extend(['--decl',k])
    subprocess.run(cmd,env=env,check=True)
    data=json.loads((out/'audit/audit.json').read_text(encoding='utf8'))
    assert set(selected)==set(row['declaration'] for row in data['definitions'])
    print(data['counts'])
    for r in data['definitions']:
        for f in r['clauses']['findings']+r['influence']['findings']:print(r['declaration'],f['kind'],f['expression'][:120])

if __name__=='__main__': main()
