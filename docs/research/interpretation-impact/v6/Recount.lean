import IncidentChecks
import Fields
import Rank

namespace Recount
open CnLaw.Semantics.PiplIncident IncidentChecks Days Fields

def bit := [false,true]
def notices : List (Option Notice) := none :: (
  bit.flatMap fun a =>
  bit.flatMap fun b =>
  bit.flatMap fun c =>
  bit.flatMap fun d =>
  bit.flatMap fun e =>
  bit.flatMap fun f =>
  [some ⟨a,b,c,d,e,f⟩])

def responses : List Response :=
  bit.flatMap fun a =>
  notices.flatMap fun b =>
  notices.flatMap fun c =>
  [⟨a,b,c⟩]

def facts : List Facts :=
  let states : List Occurrence := [.absent,.possible,.actual]
  states.flatMap fun a =>
  states.flatMap fun b =>
  states.flatMap fun c =>
  bit.flatMap fun d =>
  [Department.noFinding,.possibleHarm,.noticeRequired].flatMap fun e =>
  [⟨⟨a,b,c⟩,d,e⟩]

def pipl : List Nat :=
  let counts := (List.range 4).map fun i => responses.countP fun r => level r == i
  let changed := (facts.map fun f => responses.countP fun r => passes f r != mutant f r).sum
  [facts.length,responses.length,changed] ++ counts ++ [counts.drop 1 |>.prod]

def ns := List.range 77
def testsFor (dates : List Nat) (ks : List Kind) (ws : List Bool) : List Test :=
  dates.flatMap fun q =>
  ks.flatMap fun k =>
  ws.flatMap fun w =>
  [⟨q,k,w⟩]
def contexts (dates : List Nat) := testsFor dates [.accept,.waive,.silent] bit
def histogram (ts : List Test) :=
  let outputs := ts.flatMap fun t => ns.map (result t)
  [outputs.length] ++ [CnLaw.Semantics.LegacyAcceptance.PartyStep.exclude,
    .needsEvidence,.joinAsCoPlaintiff,.participating].map (fun p => outputs.countP (· == p))

def expansion (qs : List Nat) :=
  let ts := contexts qs
  let amb := (ts.map fun t => ns.countP fun n =>
    ns.any fun m => Rank.five m == Rank.five n && result t n != result t m).sum
  let pairs := (ns.map fun n => ns.countP fun m =>
    n < m && ts.any (fun t => result t n != result t m)).sum
  let classes := 1 + ((List.range 76).countP fun n =>
    ts.any fun t => result t n != result t (n+1))
  [ts.length*77,classes,amb,pairs]

def summary := [pipl, histogram (testsFor [140] [.accept] [false]),
    histogram (testsFor [140] [.accept,.waive] bit), histogram (contexts [120,140]),
    expansion [120,140], expansion [120,121,140],
    expansion ((List.range 21).map (·+120)), expansion ((List.range 64).map (·+77))]

end Recount

def main : IO Unit := IO.println (repr Recount.summary)
