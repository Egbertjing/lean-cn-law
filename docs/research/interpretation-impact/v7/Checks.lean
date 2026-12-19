import Impact
open Days Impact CnLaw.Semantics.LegacyAcceptance
def code : PartyStep → Nat
 | .exclude => 0
 | .needsEvidence => 1
 | .participating => 2
 | .joinAsCoPlaintiff => 3
def win : Window → Nat
 | .late => 0
 | .unestablished => 1
 | .within => 2
 | .beforeAnchor => 3
def pairCode (s : State) := [win s.1, (s.2.map win).getD 4]
def report := [Kind.accept,.waive,.silent].flatMap fun k =>
  [120,140].flatMap fun q =>
  [false,true].flatMap fun w =>
  (List.range 77).map fun n =>
    let t : Test := ⟨q,k,w⟩
    let s (r : Reading) : State :=
      let f := fun d => assessAt some r 0 (.beforeDeath (some n)) d none
      (f q, match k with | .silent => none | _ => some (f 76))
    pairCode (s .caseDeath) ++ pairCode (s .draftNotice) ++
      [code (oldStep n t),code (result t n),code (judge t (prev t)),code (judge t (source n t))]
#eval IO.println (repr report)
