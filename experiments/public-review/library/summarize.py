"""Summarize the single scan in a directory produced by replay.py."""
from pathlib import Path
import argparse
import json

LEAN='797c613eb9b6d4ec95db23e3e00af9ac6657f24b'
MATHLIB='f897ebcf72cd16f89ab4577d0c826cd14afaafc7'
BASE=Path(__file__).resolve().parent

def read(p):
    return json.loads(p.read_text(encoding='utf8'))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('run',type=Path)
    p.add_argument('--library-run',type=Path,help='Separate run of the Mathlib group')
    p.add_argument('--out',type=Path,default=Path('library-summary.json'))
    args=p.parse_args()
    keys=('modules','with_defs','definitions','excluded','scalar','visits_capped','errors','findings')
    totals=dict.fromkeys(keys,0)
    groups={}
    findings=[]
    capped=[]
    missing=[]
    errors=[]
    sources={}
    for k,modules in read(BASE/'modules.json').items():
        f=(args.library_run if k=='library' and args.library_run else args.run)/(k+'.json')
        if not f.is_file():
            missing.append(k)
            continue
        data=read(f)
        assert modules==[m['module'] for m in data]
        counts=dict.fromkeys(keys,0)
        for m in data:
            assert m['source_sha256'] and m['module'] not in sources
            sources[m['module']]=m['source_sha256']
            folder = m['module'].replace('.','/')+'.lean'
            base = ('https://github.com/leanprover-community/mathlib4/blob/'+MATHLIB+'/' if k=='library'
                    else 'https://github.com/leanprover/lean4/blob/'+LEAN+'/src/')
            counts['modules']+=1
            counts['with_defs']+=bool(m['definitions'])
            counts['definitions']+=len(m['definitions'])
            counts['excluded']+=m['excluded']
            for row in m['definitions']:
                counts['scalar']+=bool(row['influence']['stats'].get('supported'))
                if row['clauses']['stats'].get('budget_hits'):
                    capped.append(row['declaration'])
                    counts['visits_capped']+=1
                for engine in ('influence','clauses'):
                    if 'error' in row[engine]:
                        counts['errors']+=1
                        errors.append([row['declaration'],engine,row[engine]['error']])
                    for finding in row[engine]['findings']:
                        counts['findings']+=1
                        results={'group':k,'module':m['module'],'declaration':row['declaration'],
                                 'url':f"{base}{folder}#L{row['line']}-L{row['last_line']}",
                                 'source_sha256':m['source_sha256'],'engine':engine,
                                 'definition_axioms':row['axioms'],'finding':finding}
                        findings.append(results)
        groups[k]=counts
        for key in keys:totals[key]+=counts[key]
    out={'lean':LEAN,'mathlib':MATHLIB,'totals':totals,'groups':groups,'unprocessed':missing,
         'errors':errors,'budget_limited':capped,'findings':findings}
    args.out.write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
    print(totals)
    print('Missing groups',missing,'Capped definitions',capped[:8])
    print('Findings',[(r['declaration'],r['finding']['kind']) for r in findings[:8]])


if __name__=='__main__': main()
