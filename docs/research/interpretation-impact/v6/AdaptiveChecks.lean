import AdaptiveCases
import AdaptiveDays
import Recount

namespace AdaptiveChecks
open Recount Adaptive AdaptiveCases IncidentChecks

def binary {n m : Nat} (r : Fin n → Fin m → Bool) :=
  (List.finRange n).map fun i => (List.finRange m).map fun j => (r i j).toNat

def costs {n : Nat} {T : Type} (r : Fin n → T → Bool) (p : Tree T) :=
  (List.finRange n).map fun i =>
    ((List.range 8).find? fun k => run (r i) k p == some i.val).getD 99

def tables := [binary Replay.Health.bits,binary Replay.Science.bits,
  binary Replay.Firearms.bits,binary Replay.Assembly.bits,
  binary (fun i j => answer i (witnesses j))]

def depths := [costs Replay.Health.bits health,costs Replay.Science.bits science,
  costs Replay.Firearms.bits firearm,costs Replay.Assembly.bits assembly,costs answer pipl]

def dateCost {Q} (p : AdaptiveDays.Plan Q) := ns.map fun n =>
  ((List.range 8).find? fun k => AdaptiveDays.run n k p == some (Days.label n)).getD 99

def modes := (List.finRange 4).map fun i => responses.map fun r => (answer i r).toNat
def report := tables ++ [depths,[dateCost AdaptiveDays.fullPlan,dateCost AdaptiveDays.sparsePlan],modes]
end AdaptiveChecks

#eval IO.println (repr AdaptiveChecks.report)
