# RuleGauge contributors · MIT · see data/government_procurement/LICENSE
"""Render complete process records as Lean equalities, never evaluate the Lean rules here."""
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
DATA_DIR = ROOT / 'data/government_procurement'
EXAMPLES = ROOT / 'CnLaw/Examples/GovernmentProcurement'
EXP = DATA_DIR / 'low_price_review'
SOURCE = EXP / 'scenarios.json'
OUTPUT = EXAMPLES / 'AuditReplay.lean'
DEMO = DATA_DIR / 'examples/threshold.json'
SECOND = DATA_DIR / 'examples/own-price.json'

def example(z=996, review=0):
    offers=[(1,450,0),(2,900,34),(2,1000,37),(3,990,10),(4,980,10),(5,985,10)]
    if z is not None:
        offers.append((4,z,0))
    return dict(goods=True,weight=50,discount=10,unit=1,budget=1000,limit=0,
                meanPct=50,secondPct=50,capPct=45,distinct=False,decisions=[],
                bids=[dict(id=i,brand=b,price=p,quality=q,sme=False,qualified=True,
                           conforming=True,expert=False,review=review if i==1 else 0)
                      for i,(b,p,q) in enumerate(offers,1)])

def own(p=91,review=0):
    t=example(996,review)
    t['budget']=100
    t['bids']=t['bids'][:4]
    for b,(price,q) in zip(t['bids'],[(45,0),(p,27),(99,30),(100,0)]):
        b.update(brand=b['id'],price=price,quality=q)
    return t

def samples():
    sys.path.insert(0, str(Path(__file__).resolve().parent / 'low_price_review'))
    from oracle import evaluate
    cases=json.loads(SOURCE.read_text(encoding='utf8'))
    for z,v in [(None,0),(994,0),(995,0),(996,0),(996,1),(996,2)]:
        q=example(z,v)
        cases.append(dict(key=f'entry_{z}_{v}',input=q,expected=evaluate(q)))
    for p,v in [(90,0),(90,2),(91,0),(91,1),(91,2)]:
        q=own(p,v)
        cases.append(dict(key=f'own_{p}_{v}',input=q,expected=evaluate(q)))
    if len(cases)!=110 or len({r['key'] for r in cases})!=len(cases):
        raise ValueError('fixture count or repeated key')
    return cases

def atom(x):
    if type(x) is bool: return str(x).lower()
    if type(x) is int and x>=0: return str(x)
    raise ValueError(x)

def vec(items):
    return '['+','.join(items)+']'

def ns(items):
    return vec(map(atom,items))

def rec(items):
    return '⟨'+','.join(items)+'⟩'

def fields(d,names):
    return [atom(d[k]) for k in names.split()]

def source(c):
    cfg=rec(fields(c,'goods weight discount unit'))
    r=rec(fields(c,'budget limit meanPct secondPct capPct distinct'))
    bids=vec(rec([rec(fields(b,'id brand price quality sme'))]+fields(b,'qualified conforming expert review'))
             for b in c['bids'])
    return rec([cfg,r,bids,ns(c['decisions'])])

def target(t):
    if t['stage'] not in ('noOpen','noEvaluate','shortPool','review','shortValid',
                          'brandPending','invalidDecision','ranked'):
        raise ValueError(t)
    flags=vec(rec(map(atom,p)) for p in t['flags'])
    ranks=vec(rec(map(atom,p)) for p in t['ranks'])
    return rec(['.'+t['stage'],ns(t['reference']),flags,ns(t['pending']),ns(t['rejected']),
                ns(t['valid']),atom(t['base']),ns(t['selected']),ranks,rec(map(atom,t['ties']))])

def render(cases):
    out=['''-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Examples.GovernmentProcurement.RuleGauge
open RuleGauge RuleGauge.Audit
namespace RuleGauge.AuditReplay

set_option maxHeartbeats 6000000
''']
    for r in cases:
        if not re.fullmatch('[A-Za-z0-9_]+',r['key']):
            raise ValueError('key')
        name='test_'+r['key']
        out.append(f"""theorem {name} : assess
    {source(r['input'])} =
    {target(r['expected'])} := by decide +kernel
""")
    return '\n'.join(out)+'\nend RuleGauge.AuditReplay\n'

if __name__=='__main__':
    OUTPUT.write_bytes(render(samples()).encode('utf8'))
    SECOND.write_bytes((json.dumps(own(),ensure_ascii=False,indent=2)+'\n').encode('utf8'))
    DEMO.write_bytes((json.dumps(example(),ensure_ascii=False,indent=2)+'\n').encode('utf8'))
