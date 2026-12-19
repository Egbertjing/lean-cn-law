import Evidence
import Recount
namespace LossChecks
open Days Fields Evidence Recount

def ts := contexts [120,140]

def amb (hq hs : Bool) (t : Test) (n : Nat) :=
  ns.any fun m =>
    (hq || Q ⟨n,t⟩ == Q ⟨m,t⟩) && (hs || S ⟨n,t⟩ == S ⟨m,t⟩) &&
    result t n != result t m

def tally (p : Test → Nat → Bool) :=
  (ts.map fun t => ns.countP (p t)).sum

def evidenceCounts := [tally (amb true false),tally (amb false true),tally (amb true true),
  tally (fun t n => amb true true t n && !amb true false t n && !amb false true t n),
  tally (fun t n => result t n != lostDay t),tally (fun t n => result t n == lostDay t)]

def reps := [0,16,17,60,61]
def decodeCount {k : Nat} (bits : Fin 5 → Fin k → Bool) :=
  ((List.range (k+1)).map fun lost =>
    let known (n : Nat) := ((List.finRange k).filter (fun i => i.val != lost)).map (bits (code n))
    let decode (n : Nat) := reps.find? (fun x => known x == known n)
    tally fun t n => (decode n).any (fun x => result t n == result t x)).sum

def classCount (tests : List Test) :=
  (ns.map fun n => tests.map (fun t => result t n)).eraseDups.length

def trial (tests : List Test) :=
  let ds := (tests.map Test.q).eraseDups
  let counts := ds.map fun d => classCount (DayLoss.survivor tests d)
  [tests.length,ds.length,classCount tests,counts.count 62]

-- All selected columns have consecutive output classes. Check adjacent
-- boundaries here and whole row signatures separately in Python.
def pairs :=
  let days := DayLoss.calendar
  let cuts := ((List.range 61).map (·+16)).map fun b =>
    (DayLoss.backup.filter fun t => result t (b-1) != result t b).map Test.q
  let ds := days.flatMap fun i => (days.filter (i < ·)).map fun j => (i,j)
  let failed := ds.filter fun (i,j) => cuts.any fun cs => cs.all (fun d => d == i || d == j)
  [ds.length, failed.length,failed.countP (fun (i,j) => i+1 == j),
    failed.countP (fun (i,j) => i == 77 && j == 136)]

def lossData := [evidenceCounts, [decodeCount Erasure.signature,decodeCount Erasure.parity],
  trial selected, trial DayLoss.backup,pairs]
end LossChecks
#eval LossChecks.lossData
