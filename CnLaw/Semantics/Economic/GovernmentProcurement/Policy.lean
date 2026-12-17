-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Semantics.Economic.GovernmentProcurement.Policy.Identity
import CnLaw.Semantics.Economic.GovernmentProcurement.Policy.Rate
import CnLaw.Semantics.Economic.GovernmentProcurement.Policy.Domestic
import CnLaw.Semantics.Economic.GovernmentProcurement.Policy.Green
import CnLaw.Semantics.Economic.GovernmentProcurement.Policy.Stack
import CnLaw.Semantics.Economic.GovernmentProcurement.Policy.Rank
import CnLaw.Semantics.Economic.GovernmentProcurement.Policy.Bridge

/-!
Policy price preferences, several at once. Entry point for 06_policy_preferences.
`Preference` (single common SME rate) and `Fulfil.SME` (reservations) are
used, not changed.
-/
