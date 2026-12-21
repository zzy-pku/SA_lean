"""Summarize the four distinct runs. Run from project root with the path to a complete suite."""
from pathlib import Path
import json
import sys
from scan import REV, DIGEST

BASE=f"https://github.com/trishullab/clever/blob/{REV}"
CASES={
 5:("output","singleton_witness singleton_intersperse singleton_official"),
 12:("previous","longest_content_unused"),
 30:("uncertain_order","reversed_filter"),
 35:("outside_intended_domain","max_unique"),
 44:("adjacent","base_illegal_symbol base_empty"),
 45:("direct","area_iff zero_area_always_accepted"),
 68:("output","pluck_witness"),
 69:("output","singleton_search"),
 70:("benign","nat_lower_bound"),
 72:("output","correctness alwaysFalse permitted_on_true_case different_answer"),
 85:("direct","odd_index_arbitrary"),
 109:("adjacent","fake_rotation rejects_empty_rotation"),
 110:("human_inferred_converse","exchange_yes"),
 122:("adjacent","no_small_entry all_large_impossible"),
 126:("direct","sorted_arbitrary"),
 134:("adjacent","punctuation_accepted punctuation_correct_rejected digit_accepted"),
 159:("output","carrots_witness"),
}
GUARDS={"pluck":68,"frequency":69,"flying":72,"maximum":35}

def summarize(directory):
    read=lambda name:json.loads((directory/name).read_text(encoding='utf8'))
    meta=read('run01/inventory.json')
    assert meta['revision']==REV
    scans={q:read(q+'/audit/audit.json' if q!='guarded' else q+'/audit.json') for q in ('run01','supplement','relations01','guarded')}
    raw={d['declaration']:d for k in ('run01','supplement') for d in scans[k]['definitions']}
    assert len(raw)==130 and sum(len(d['clauses']['findings']) for d in raw.values())==19
    original=meta['metadata']
    skipped={k:v for k,v in meta['excluded'].items() if k in original and k not in raw}
    skipped.update(read('supplement/inventory.json')['excluded'])
    assert len(skipped)==31
    scope={
      "upstream":BASE+"/README.md","source_digest":DIGEST,"lean_upstream":"4.27.0","lean_used":"4.24.0",
      "all":len(original),"included":sorted(original[k]['problem'] for k in raw),
      "in_previous_or_subset":sorted(original[k]['problem'] for k in raw if original[k]['or_subset']),
      "skipped":skipped,
      "budgets":{k:d['clauses']['stats']['budget_hits'] for k,d in raw.items() if d['clauses']['stats']['budget_hits']},
      "counts_per_run":{k:v['counts'] for k,v in scans.items()},
      "errors":{k:v['errors'] for k,v in scans.items() if v['errors']},
      "output_search":{},"guarded_search":{},"review":[]
    }
    for run,label in [('relations01','output_search'),('guarded','guarded_search')]:
        for d in scans[run]['definitions']:
            name=d['declaration']
            i=int(name[1:].split('.')[0]) if run=='relations01' else GUARDS[name.split('.')[1]]
            a=d['ambiguity']
            scope[label][i]={k:a.get(k) for k in ('status','stats','findings','reason')}
    for i,(group,lemmas) in CASES.items():
        key=f'C{i}.problem_spec'
        info=original[key]
        line={5:75,72:101}.get(i,info['to'])
        proof='WillFly.lean' if i==72 else 'ManualReview.lean'
        log=(directory/('fly-axioms.txt' if i==72 else 'manual-axioms.txt')).read_text(encoding='utf-8-sig')
        assert 'sorryAx' not in log and all('.'+lemma+"'" in log for lemma in lemmas.split())
        item={"problem":i,"classification":group,"origin":f"{BASE}/{info['path']}#L3-L{line}",
            "spec":info,"alerts":raw[key]['clauses']['findings'],"proof":proof,"theorems":lemmas.split()}
        scope["review"].append(item)
    assert sum(len(r['alerts']) for r in scope['review'])==19
    assert all(i in CASES for k in ('output_search','guarded_search') for i,r in scope[k].items() if r['status']=='found')
    (directory/'evidence.json').write_text(json.dumps(scope,ensure_ascii=False,indent=2),encoding='utf8')
    print("Reviewed",len(CASES),"of which 13 confirmed beyond C12. Prior OR subset overlap",len(scope["in_previous_or_subset"]))

if __name__=='__main__':
    if len(sys.argv) != 2:
        sys.exit("usage: evidence.py RUN_DIRECTORY")
    summarize(Path(sys.argv[1]))
