import Migration
import Recount
namespace Appendix
open Days Recount CnLaw.Semantics.LegacyAcceptance

def encode : PartyStep → Nat
  | .exclude => 0
  | .needsEvidence => 1
  | .joinAsCoPlaintiff => 2
  | .participating => 3

def columns := (contexts ((List.range 64).map (·+77))).map fun t =>
  ns.map fun n => encode (result t n)

def report := [columns, (Migration.plans false).map Migration.indices,
  (Migration.plans true).map Migration.indices, [Migration.histogram]]
end Appendix
#eval IO.println (repr Appendix.report)
