# RuleGauge contributors · MIT · see data/government_procurement/LICENSE
"""Render decidable Lean propositions from independent integer fixtures."""
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
DATA_DIR = ROOT / 'data/government_procurement'
EXAMPLES = ROOT / 'CnLaw/Examples/GovernmentProcurement'
DATA = DATA_DIR / 'replay.json'
OUTPUT = EXAMPLES / 'Replay.lean'

def render(items):
    lines = ['''-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Examples.GovernmentProcurement.RuleGauge
open RuleGauge
namespace RuleGauge.Replay

set_option maxHeartbeats 4000000

def equalRow (x y : Row) : Bool :=
  x.id == y.id && x.adjusted == y.adjusted &&
  x.den != 0 && y.den != 0 && x.num * y.den == x.den * y.num &&
  x.brandTop == y.brandTop && x.globalTop == y.globalTop

def sameRows : List Row → List Row → Bool
  | [], [] => true
  | x::xs, y::ys => equalRow x y && sameRows xs ys
  | _, _ => false

def agrees (w d : Nat) (xs : List Bid) (b : Nat) (rs : List Row) : Bool :=
  let c : Config := ⟨true,w,d,1⟩
  Cases.accepted c xs && base d xs == b && sameRows (xs.map (row c xs)) rs

''']
    def lean(t):
        if isinstance(t,bool):
            return str(t).lower()
        if type(t) is int and t>=0:
            return str(t)
        raise ValueError('expected Bool or Nat')
    def record(values):
        return '⟨'+','.join(lean(v) for v in values)+'⟩'
    def block(rows,keys):
        return '['+','.join(record(r[k] for k in keys.split()) for r in rows)+']'
    if len({r['key'] for r in items})!=len(items):
        raise ValueError('duplicate key')
    for r in items:
        if not re.fullmatch('[a-zA-Z0-9_]+',r['key']):
            raise ValueError(r['key'])
        bids = block(r['bids'],'id brand price quality sme')
        expected = block(r['expected'],'id adjusted num den brandTop globalTop')
        name = 'verify_'+r['key']
        lines.append(f"""theorem {name} : agrees {lean(r['weight'])} {lean(r['discount'])}
    {bids}
    {lean(r['base'])} {expected} = true := by decide +kernel
""")
    lines.append('end RuleGauge.Replay\n')
    return '\n'.join(lines)

if __name__ == '__main__':
    OUTPUT.write_text(render(json.loads(DATA.read_text(encoding='utf-8'))),encoding='utf-8')
