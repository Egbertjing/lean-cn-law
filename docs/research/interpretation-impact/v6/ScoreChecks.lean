import Pricing
open Pricing
def reportScores (vs : List Score) := vs.map fun v => [v.1,v.2]
#eval IO.println (repr ([exactScores (incident fee prior) rows,
  exactScores (incident fee (fun _ => 1)) rows,
  exactScores (incident (fun _ => 1) prior) rows,
  exactScores dates (List.finRange 5)].map reportScores))
