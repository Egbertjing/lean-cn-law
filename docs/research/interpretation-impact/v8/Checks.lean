import Review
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
    let x : Fields.Input := ⟨n,t⟩
    let flags (r : Reading) :=
      let step := Review.composed r x
      [code step,(Review.joinNow step).toNat,(Review.pending step).toNat,
        ((Review.answer r x).map Bool.toNat).getD 2]
    pairCode (s .caseDeath) ++ pairCode (s .draftNotice) ++
      [code (oldStep n t),code (result t n),code (judge t (prev t)),code (judge t (source n t))] ++
      pairCode (Review.altStates x) ++ [code (Review.alt x)] ++ flags .caseDeath ++ flags .draftNotice
#eval IO.println (repr report)
