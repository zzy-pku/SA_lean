"""Check the VERINA reference implementation against its examples with Lean.

Run from the SA_lean root:
python -X utf8 experiments/public-review/verina/check_reference.py --archive verina.zip --out sa-output/reference
The validated archive is used only for its definitions up to the postcondition,
plus typed data literals; no upstream build commands or proof scripts are run.
"""
from pathlib import Path
from zipfile import ZipFile
import re,json,collections,hashlib,subprocess,argparse,os
p=argparse.ArgumentParser()
p.add_argument('--lean',default='lean')
p.add_argument('--archive',type=Path,required=True)
p.add_argument('--out',type=Path,required=True)
args=p.parse_args()
archive=args.archive
out=args.out.resolve()
out.mkdir(parents=True,exist_ok=False)
z=ZipFile(archive)
ts={('A' if 'advanced' in n else 'B')+n.split('/')[-2].rsplit('_',1)[1]:n for n in z.namelist() if n.endswith('/task.lean') and '/datasets/verina/verina_' in n}
# ZIP folder names vary between GitHub branch and commit downloads.
h=hashlib.sha256()
for key in sorted(ts):
    for item in ('task.lean','test.json','task.json'):
        path=ts[key].replace('task.lean',item)
        if z.getinfo(path).file_size>1_000_000:
            raise ValueError("unexpected size")
        h.update((key+'/'+item).encode()+bytes([0])+hashlib.sha256(z.read(path)).digest())
if len(ts)!=189 or h.hexdigest()!="beae47cd493816d1d4de75e5e54e651dc2edc85a2c6a848cc8125f7e6022c1bf":
    raise ValueError("wrong VERINA sources or test data")
def get(k,name='task.lean'):return z.read(ts[k].replace('task.lean',name)).decode()
def prefix(k):return get(k).split('-- !benchmark @start postcond_aux')[0]
def spec(k):return json.loads(get(k,'task.json'))['signature']
def tests(k):return json.loads(get(k,'test.json'))
def literal(v,ty):
    if ty=='String': tok=json.dumps(v,ensure_ascii=False)
    elif ty=='Char':
        assert len(v)==1 and v not in "'\\\n"
        tok=repr(v)
    elif ty=='Bool':
        tok=str(v).lower()
        assert tok in ('true','false')
    elif ty=='Int -> Bool':
        assert re.fullmatch(r'fun x => x (==|>|<) (\d+)',v)
        tok=v
    elif ty=='UInt8':
        assert 0<=int(v)<=255
        tok=str(v)
    else:
        tok=('#' if ty.startswith('Array ') and isinstance(v,list) else '')+str(v)
        if not re.fullmatch(r"""(?:[#0-9,\[\]()\- ]|some|none|true|false|'[a-zA-Z0-9 !]'|"[a-zA-Z0-9 ]*")+""",tok) or '--' in tok:
            raise ValueError(f'unsupported literal {tok[:38]}')
    return f"({tok} : {ty})"
def witness(k,row):
    "Produce only proof terms for the original existential preconditions."
    if k=='B32':return '(by unfold swapFirstAndLast_precond; decide)'
    if k not in ('B24','B40','B45','B69','B70'):return None
    xs=json.loads(next(iter(row['input'].values())).lstrip('#'))
    if k in ('B24','B45'):
        a=next(i for i in xs if i%2==0)
        b=next(i for i in xs if i%2==1)
        return f'⟨by decide, ⟨{a}, by decide, by decide⟩, ⟨{b}, by decide, by decide⟩⟩'
    if k=='B40':
        i=next(i for i,v in enumerate(xs) if v!=xs[0])
        return f'⟨by decide, 0, {i}, by decide, by decide, by decide⟩'
    if k=='B69':i=xs.index(row['input']['e'])
    if k=='B70':
        op,value=re.fullmatch(r'fun x => x (==|>|<) (\d+)',row['input']['P']).groups()
        n=int(value)
        i=next(i for i,v in enumerate(xs) if {'==':v==n,'>':v>n,'<':v<n}[op])
    return f'⟨{i}, by decide, by decide⟩'

def call(k,row):
    sig=spec(k); name=sig['name']; ret=sig['return_type']
    inputs=' '.join(literal(row['input'][p['param_name']],p['param_type']) for p in sig['parameters'])
    exp=literal(row['expected'],ret)
    neg=', '.join(literal(v,ret) for v in row['unexpected'])
    h=' h' if 'h_precond' in prefix(k) else ''
    value=f'let y := {name} {inputs}{h}; if [{neg}].contains y then "rejected " ++ reprStr y else if y == {exp} then "ok" else "diff " ++ reprStr y'
    w=witness(k,row)
    if w:return f'let h : {name}_precond {inputs} := {w}; {value}'
    return f'if h : {name}_precond {inputs} then {value} else "invalid"'
start='import Std\nset_option maxHeartbeats 2000000\nset_option linter.unusedVariables false\n'
def build(keys):
    lines=start.splitlines(); locs={}; excluded={}
    for k in keys:
        s=prefix(k)
        if k=='A10':
            excluded[k]='requires Mathlib Nat.Prime';continue
        if re.search(r'\b(unsafe|axiom|instance|run_cmd|initialize|IO\.|macro|elab|partial|syntax|sorry|set_option)\b|^#',s,re.M):
            excluded[k]='axiom or custom instance';continue
        s=re.sub(r'^import .*','',s,flags=re.M)
        block=[f'namespace {k}',*s.splitlines()]
        try:
            for i,row in enumerate(tests(k)):
                block.append(f'#eval "REF:{k}/{i} " ++ ({call(k,row)})')
        except (ValueError,AssertionError) as e:excluded[k]=str(e);continue
        block.append(f'end {k}')
        for i in range(len(lines)+1,len(lines)+1+len(block)):locs[i]=k
        lines.extend(block)
    return '\n'.join(lines)+'\n',locs,excluded
def execute(keys,label):
    src,locs,excluded=build(keys)
    source=out/(label+'.lean')
    source.write_text(src,encoding='utf8')
    p=subprocess.run([args.lean,str(source)],text=True,encoding='utf8',errors='replace',capture_output=True,timeout=210,env={**os.environ,'LEAN_NUM_THREADS':'2','LEAN_PATH':''})
    log=p.stdout+'\n'+p.stderr
    (out/(label+'.log')).write_text(log,encoding='utf8')
    errors={}
    for n,msg in re.findall(r'\.lean:(\d+):\d+: error[^:]*:(.*)',log):
        errors.setdefault(locs[int(n)],msg.strip())
    print(label,p.returncode,len(keys),'tasks',len(excluded),'excluded',len(errors),'errors',str(errors)[:650],flush=True)
    if p.returncode and not errors:raise RuntimeError(log[-500:])
    return log,{**errors,**excluded}
if __name__=='__main__':
    keys=list(ts);errors={}
    for label in ('reference','retry'):
        log,excluded=execute(keys,label)
        if not excluded: break
        errors.update(excluded);keys=[k for k in keys if k not in excluded]
    if excluded:raise RuntimeError("no clean batch")
    rows={}
    for l in log.splitlines():
        if not l.startswith('"REF:'):continue
        ix,status=json.loads(l)[4:].split(" ",1)
        assert ix not in rows
        rows[ix]=status
    assert set(rows)=={k+'/'+str(i) for k in keys for i in range(len(tests(k)))}
    stats=collections.Counter(v.split(' ',1)[0] for v in rows.values())
    print('statistics',len(rows),stats,'excluded',list(errors),flush=True)
    print({i:v for i,v in rows.items() if v!='ok'})
    (out/'summary.json').write_text(json.dumps({'revision':z.comment.decode(),'excluded':errors,'task_ids':keys,'tested':len(rows),'counts':stats,'unexpected_checked':sum(len(row['unexpected']) for k in keys for row in tests(k)), 'outputs':rows},ensure_ascii=False,indent=2)+'\n',encoding='utf8')
