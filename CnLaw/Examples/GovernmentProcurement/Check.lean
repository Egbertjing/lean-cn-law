-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Semantics.Economic.GovernmentProcurement.Pipeline
import Lean.Data.Json

open RuleGauge Lean

namespace RuleGauge.App

private def onlyFields (j : Json) (allowed : List String) : Except String Unit := do
  let o ← j.getObj?
  o.forM fun k _ => do
    if !(allowed.contains k) then throw s!"unexpected key {k}"

private def commonBid (j : Json) : Except String Bid := do
  return ⟨← j.getObjValAs? Nat "id", ← j.getObjValAs? Nat "brand",
    ← j.getObjValAs? Nat "price", ← j.getObjValAs? Nat "quality", ← j.getObjValAs? Bool "sme"⟩

private def bidOf (j : Json) : Except String Bid := do
  onlyFields j ["id","brand","price","quality","sme"]
  commonBid j

private def configOf (j : Json) : Except String Config := do
  return ⟨← j.getObjValAs? Bool "goods", ← j.getObjValAs? Nat "weight",
    ← j.getObjValAs? Nat "discount", ← j.getObjValAs? Nat "unit"⟩

private def rowJson (r : Row) : Json :=
  let g := Nat.gcd r.num r.den
  Json.mkObj [("id", toJson r.id), ("adjusted", toJson r.adjusted),
    ("num", toJson (r.num / g)), ("den", toJson (r.den / g)),
    ("brandTop", toJson r.brandTop), ("globalTop", toJson r.globalTop)]

private def rankJson (r : Rank) : Json :=
  Json.mkObj [("id",toJson r.id),("byOriginal",toJson r.byOriginal),
    ("byAdjusted",toJson r.byAdjusted)]

def evaluate (j : Json) : Except String Json := do
  onlyFields j ["goods","weight","discount","unit","bids"]
  let c ← configOf j
  let arr ← (← j.getObjVal? "bids").getArr?
  let xs ← arr.toList.mapM bidOf
  check c xs
  let rs := rankRows c xs
  return Json.mkObj [
    ("base",toJson (base c.discount xs)), ("priceScale",toJson (100:Nat)),
    ("rows",toJson (xs.map fun x => rowJson (row c xs x))),
    ("brandDecisionNeeded",toJson rs.isNone),
    ("ranks",toJson (rs.map fun r => r.map rankJson))]

private def submissionOf (j : Json) : Except String Audit.Submission := do
  onlyFields j ["id","brand","price","quality","sme","qualified","conforming","expert","review"]
  return ⟨← commonBid j, ← j.getObjValAs? Bool "qualified", ← j.getObjValAs? Bool "conforming",
    ← j.getObjValAs? Bool "expert", ← j.getObjValAs? Nat "review"⟩

private def auditOf (j : Json) : Except String Audit.File := do
  onlyFields j ["goods","weight","discount","unit","budget","limit","meanPct","secondPct",
    "capPct","distinct","decisions","bids"]
  let c ← configOf j
  let rules : Audit.Standards := ⟨← j.getObjValAs? Nat "budget", ← j.getObjValAs? Nat "limit",
    ← j.getObjValAs? Nat "meanPct", ← j.getObjValAs? Nat "secondPct",
    ← j.getObjValAs? Nat "capPct", ← j.getObjValAs? Bool "distinct"⟩
  let arr ← (← j.getObjVal? "bids").getArr?
  let bids ← arr.toList.mapM submissionOf
  let a : Audit.File := ⟨c,rules,bids,← j.getObjValAs? (List Nat) "decisions"⟩
  if !rules.legalWindow then throw "budget, limit or percentages outside the modeled window"
  if !a.wellFormed then throw "invalid weight, unit, discount, bid, review code or duplicate id"
  return a

def audit (j : Json) : Except String Json := do
  let a ← auditOf j
  let r := Audit.assess a
  if r.stage == .invalidInput then throw "numeric or pool validation failed"
  let computed := r.stage == .ranked || r.stage == .brandPending || r.stage == .invalidDecision
  let rows := if computed then a.admitted.map (fun b => rowJson (row a.config a.admitted b)) else []
  let tied := if computed then (tiedLeaders a.config a.admitted).map
      (fun x => Json.mkObj [("id",toJson x.id),("brand",toJson x.brand)]) else []
  let sample := a.summary
  let diagnostics := if r.reference.isEmpty then Json.null else Json.mkObj [
    ("n",toJson sample.n),("total",toJson sample.total),
    ("secondPrice",toJson sample.secondPrice),("ceiling",toJson a.rules.ceiling)]
  return Json.mkObj [
    ("stage", toJson r.stage.label), ("reference",toJson r.reference),
    ("flags",toJson (r.flags.map fun e => [e.1,e.2])),
    ("pending",toJson r.pending),("rejected",toJson r.rejected),("valid",toJson r.valid),
    ("base",toJson r.base),("selected",toJson r.selected),
    ("ranks",toJson (r.ranks.map fun k => [k.id,k.byOriginal,k.byAdjusted])),
    ("ties",toJson [r.ties.1,r.ties.2]),("priceScale",toJson (100:Nat)),
    ("tiedLeaders",toJson tied),("sample",diagnostics),("rows",toJson rows)]

/-- Each mode has fixed object shapes with literal ASCII keys
and natural-number or Boolean leaves. Check lexical restrictions
before parsing so exponents cannot alter an integer or consume excessive work. -/
def parseRequest (full : Bool) (s : String) : Except String Json := do
  if s.contains '\\' || s.contains '.' || s.contains '-' || s.contains '+' then
    throw "use literal keys and unsigned integer tokens"
  let chars := s.toList
  if (chars.zip chars.tail).any (fun p => p.1.isDigit && (p.2 == 'e' || p.2 == 'E')) then
    throw "scientific notation is outside scope"
  let j ← Json.parse s
  let xs ← (← j.getObjVal? "bids").getArr?
  let size := if full then 12 + 9 * xs.size else 5 * (xs.size + 1)
  if chars.count ':' != size then throw "duplicate or missing key"
  if full then audit j else evaluate j


def run (args : List String) : IO UInt32 := do
  if args != [] && args != ["audit"] then
    IO.eprintln "usage: rulegauge [audit] < input.json"
    return 1
  let data ← (← IO.getStdin).readToEnd
  match parseRequest (args == ["audit"]) data with
  | .ok j => IO.println j.compress; return 0
  | .error err => IO.eprintln s!"input rejected: {err}"; return 1

end RuleGauge.App
