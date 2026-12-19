import Fee
open Fee CnLaw.Semantics.PropertyOvercharge
def ev := [Evidence.no,.unknown,.yes]
def code : Evidence → Nat | .no => 0 | .unknown => 1 | .yes => 2
def grid := ev.flatMap fun a => ev.flatMap fun b => ev.flatMap fun c =>
  ev.map fun d => (a,b,c,d)
def fs := grid.map fun (b,v,e,o) =>
  { lawfulIncrease with contractBreach := b, collectiveDecision := v, existingTermImplementation := e, otherAdjustmentRequirements := o }
def rs := grid.flatMap fun (u,d,c,r) =>
  [none,some 0,some 1,some 100].map fun m => RemedyFacts.mk u d c r m
def score (f : ChargeFacts) (r : RemedyFacts) (a : AdjustmentReading) :=
  let v := original a f r
  [code (illegalCharge a f),code v.1,code v.2.1,(v.2.2.map Nat.succ).getD 0]
def main : IO Unit := do
  IO.println (toString (grid.map fun (a,b,c,d) => code (breach { lawfulIncrease with
    contractBreach := a, lawBreach := b, regulationBreach := c, departmentalRuleBreach := d })))
  for f in fs do
    for r in rs do
      IO.println (toString (score f r .strict ++ score f r .existingTerm))
