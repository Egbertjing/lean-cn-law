import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国农村集体经济组织法》设立条件、合并分立与财产归属
2024-06-28 通过，2025-05-01 施行。https://nyncw.sh.gov.cn/fl/20250430/dd5888fc8fe649b8b4f213fc972d9b7a.html

先核第19、20条的条件及章程内容，再核第32条少人数监督方案。
第23、24条区分报批、通知与债务处理，第36、40条区分财产本身与收益权。
只处理本法所指农村集体经济组织。未核或相互矛盾的单项证据输入未定。
-/

namespace CnLaw.Semantics.CivilCommercial.CollectiveEconomy.FormationAndDivision
open CnLaw CnLaw.Organization

/-- 设立所需条件，名称和住所同属一项，两者都须符合本法。 -/
@[legal_model, legal_non_action] inductive Requirement where
  | members | property | charter | nameAndDomicile | organs
  deriving DecidableEq, Repr

@[legal_model] def requirements : LegalModel (List Requirement) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 19 "1"
       "农村集体经济组织应当具备下列条件："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 19 "1.1"
       "（一）有符合本法规定的成员；", .relatedProvision, "第1项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 19 "1.2"
       "（二）有符合本法规定的集体财产；", .relatedProvision, "第2项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 19 "1.3"
       "（三）有符合本法规定的农村集体经济组织章程；", .relatedProvision, "第3项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 19 "1.4"
       "（四）有符合本法规定的名称和住所；", .relatedProvision, "第4项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 19 "1.5"
       "（五）有符合本法规定的组织机构。", .relatedProvision, "第5项"⟩]
     conclusion := "设立所需条件，名称和住所同属一项，两者都须符合本法。"
     scopeNote := "按项审查，不判断登记效力。" },
   [.members, .property, .charter, .nameAndDomicile, .organs]⟩

@[legal_model] def requirementsMapping : LegalModel.EnumerationMapping requirements :=
  { entries := [
      ("有符合本法规定的成员", [.members]),
      ("有符合本法规定的集体财产", [.property]),
      ("有符合本法规定的农村集体经济组织章程", [.charter]),
      ("有符合本法规定的名称和住所", [.nameAndDomicile]),
      ("有符合本法规定的组织机构", [.organs])] }

/-- 章程应载内容，按项核齐全部要素。末项核实一切其他应载事项均已记载，不假定必有额外事项。 -/
@[legal_model, legal_non_action] inductive Clause where
  | identity | membership | organs | management | income | change | other
  deriving DecidableEq, Repr

@[legal_model] def clauses : LegalModel (List Clause) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 20 "1"
       "农村集体经济组织章程应当载明下列事项："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 20 "1.1"
       "（一）农村集体经济组织的名称、法定代表人、住所和财产范围；", .relatedProvision, "第1项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 20 "1.2"
       "（二）农村集体经济组织成员确认规则和程序；", .relatedProvision, "第2项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 20 "1.3"
       "（三）农村集体经济组织的机构；", .relatedProvision, "第3项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 20 "1.4"
       "（四）集体财产经营和财务管理；", .relatedProvision, "第4项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 20 "1.5"
       "（五）集体经营性财产收益权的量化与分配；", .relatedProvision, "第5项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 20 "1.6"
       "（六）农村集体经济组织的变更和注销；", .relatedProvision, "第6项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 20 "1.7"
       "（七）需要载明的其他事项。", .relatedProvision, "第7项"⟩]
     conclusion := "章程应载内容，按项核齐全部要素。末项核实一切其他应载事项均已记载，不假定必有额外事项。"
     scopeNote := "按项审查，不判断登记效力。" },
   [.identity, .membership, .organs, .management, .income, .change, .other]⟩

@[legal_model] def clausesMapping : LegalModel.EnumerationMapping clauses :=
  { entries := [
      ("农村集体经济组织的名称、法定代表人、住所和财产范围", [.identity]),
      ("农村集体经济组织成员确认规则和程序", [.membership]),
      ("农村集体经济组织的机构", [.organs]),
      ("集体财产经营和财务管理", [.management]),
      ("集体经营性财产收益权的量化与分配", [.income]),
      ("农村集体经济组织的变更和注销", [.change]),
      ("需要载明的其他事项", [.other])] }

/-- 每项输入表示该项所要求的内容是否全部载明。 -/
@[legal_model] def charterContents : LegalModel ((Clause → FactStatus) → FactStatus) :=
  ⟨{ source := clauses.reading.source
     methods := [.literal]
     conclusion := "任一必要事项漏载即不齐备。"
     scopeNote := "仅核内容齐备，不核备案。"
     externalFacts := ["逐项记载情况及其他应载事项范围。"] },
   fun recorded => FactStatus.all (clauses.expected.map recorded)⟩

theorem charter_iff (r : Clause → FactStatus) :
    charterContents.expected r = .established ↔
      ∀ c ∈ clauses.expected, r c = .established := by
  change FactStatus.all _ = _ ↔ _
  simp [FactStatus.all_eq_established_iff]

/-- 章程项输入仅核内容齐备以外的其余章程要求。 -/
@[legal_model] def formation :
    LegalModel ((Requirement → FactStatus) → (Clause → FactStatus) → FactStatus) :=
  ⟨{ source := requirements.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨clauses.reading.source, .relatedProvision, "章程还须核对第20条所列内容。"⟩]
     conclusion := "五项均须符合本法，章程项还要求应载内容齐备。"
     scopeNote := "只核第19条第1款，不推定应当设立或已取得登记。"
     externalFacts := ["成员、财产、其余章程要求、名称和住所、组织机构分别是否合规及章程记载。"] },
   fun facts recorded =>
     (FactStatus.all (requirements.expected.map facts)).and (charterContents.expected recorded)⟩

theorem formation_iff (f : Requirement → FactStatus) (r : Clause → FactStatus) :
    formation.expected f r = .established ↔
      (∀ i ∈ requirements.expected, f i = .established) ∧
      (∀ c ∈ clauses.expected, r c = .established) := by
  change FactStatus.and (FactStatus.all _) (charterContents.expected r) = _ ↔ _
  simp [FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff, charter_iff]

/-- 即使成员等条件全具备，漏载变更和注销仍有独立影响。 -/
example : formation.expected (fun _ => .established)
    (fun c => if c = .change then .negated else .established) = .negated := by decide

/-- 提议以监事代替监事会，输入为成员较少的认定和拟设人数。 -/
@[legal_model] def alternative :
    LegalModel (FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 32 "1"
       "农村集体经济组织设监事会，成员较少的可以设一至二名监事"
     methods := [.literal]
     conclusion := "采用单设监事方案须成员较少，人数含一名和二名两个端点。"
     scopeNote := "不规定监事会人数或任期，不量化成员较少。"
     externalFacts := ["成员较少与否、拟设监事人数。"] },
   fun small count => small.and (match count with
     | none => .undetermined
     | some n => .ofBool (decide (1 ≤ n ∧ n ≤ 2)))⟩

theorem alternative_iff (s : FactStatus) (n : Nat) :
    alternative.expected s (some n) = .established ↔
      s = .established ∧ (n = 1 ∨ n = 2) := by
  change s.and (.ofBool (decide (1 ≤ n ∧ n ≤ 2))) = _ ↔ _
  rw [FactStatus.and_eq_established_iff]
  by_cases h : 1 ≤ n ∧ n ≤ 2 <;> simp [h, FactStatus.ofBool] <;> omega

theorem alternative_edges (s : FactStatus) :
    alternative.expected s (some 0) = .negated ∧
    alternative.expected s (some 1) = s ∧ alternative.expected s (some 2) = s ∧
    alternative.expected s (some 3) = .negated ∧
    alternative.expected s none = (if s = .negated then .negated else .undetermined) := by
  cases s <;> decide

/-- 合并前对清产核资及据此编制的两份文件分别取证。 -/
@[legal_model] def mergerAccounts :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 23 "1"
       "农村集体经济组织合并的，应当在清产核资的基础上编制资产负债表和财产清单。"
     methods := [.literal]
     conclusion := "资产负债表和财产清单均须以清产核资为基础。"
     scopeNote := "只核文件准备，不替代成员大会决定。"
     externalFacts := ["清产核资、据此编制资产负债表、据此编制财产清单。"] },
   fun inventoried balance inventory => inventoried.and (balance.and inventory)⟩

/-- 合并各方名册完整时，分别输入首两方及其余各方的成员大会决定。
后两项分别核决定后的法定审核、审核后向有权政府报批并获准。 -/
@[legal_model] def merger :
    LegalModel (FactStatus → FactStatus → List FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 23 "2"
       "农村集体经济组织合并的，应当由各自的成员大会形成决定，经乡镇人民政府、街道办事处审核后，报县级以上地方人民政府批准。"
     methods := [.literal]
     conclusion := "每一方都要形成决定，审核在报批前。"
     scopeNote := "限已核清参与合并的各方。只核第2款，不判断批准效力。"
     externalFacts := ["各自决定、其后乡镇人民政府或街道办事处按管辖审核、再报县级以上地方人民政府批准。"] },
   fun a b rest review approval =>
     (FactStatus.all (a :: b :: rest)).and (review.and approval)⟩

theorem merger_iff (a b : FactStatus) (xs : List FactStatus) (r p : FactStatus) :
    merger.expected a b xs r p = .established ↔
      (∀ x ∈ a :: b :: xs, x = .established) ∧ r = .established ∧ p = .established := by
  change FactStatus.and (FactStatus.all _) (r.and p) = _ ↔ _
  rw [FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff,
    FactStatus.and_eq_established_iff]

/-- 分立只核分立前组织的决定。三项按先后关系分别取证。 -/
@[legal_model] def division :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 24 "2"
       "农村集体经济组织分立的，应当由成员大会形成决定，经乡镇人民政府、街道办事处审核后，报县级以上地方人民政府批准。"
     methods := [.literal]
     conclusion := "分立前的成员大会形成决定后经审核再报批，不另要求分立后各方先行决定。"
     scopeNote := "仅核第2款的程序，不用批准反推程序完备。"
     externalFacts := ["成员大会决定、随后由有管辖权的乡镇人民政府或街道办事处审核、再报县级以上地方人民政府批准。"] },
   fun assembly review approval => assembly.and (review.and approval)⟩

theorem division_iff (a r p : FactStatus) :
    division.expected a r p = .established ↔
      a = .established ∧ r = .established ∧ p = .established := by
  cases a <;> cases r <;> cases p <;> decide

theorem additional_party (xs : List FactStatus) :
    division.expected .established .established .established = .established ∧
    merger.expected .established .negated xs .established .established = .negated := by
  exact ⟨rfl, rfl⟩

/-- 同一债权人的通知。第一项核实际获批，第二项为自获批至通知依法计入的日数。
获批未证成或时间证据不可靠时，不判该次通知是否在期内。 -/
@[legal_model] def notice :
    LegalModel (FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 23 "3"
       "农村集体经济组织应当在获得批准合并之日起十日内通知债权人"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 24 "3"
       "农村集体经济组织应当在获得批准分立之日起十日内通知债权人。", .relatedProvision, "分立与合并各以对应批准为起点。"⟩]
     conclusion := "十日内含第十日，两种情形均以实际批准为起点。"
     scopeNote := "仅比较已发生的通知，不判断未通知的责任、公告或登记期限。"
     assumptions := ["同日获批后通知计零。起算、顺延和通知是否完成由外部核实，批准前的通知不得折成零日。"]
     externalFacts := ["获批、针对该债权人的通知及依法计入日数。"] },
   fun approved days =>
     if approved = .established then
       match days with
       | none => .undetermined
       | some d => .ofBool (decide (d ≤ 10))
     else .undetermined⟩

theorem notice_iff (p : FactStatus) (d : Nat) :
    notice.expected p (some d) = .established ↔ p = .established ∧ d < 11 := by
  cases p <;> by_cases h : d ≤ 10 <;> simp [notice, FactStatus.ofBool, h] <;> omega

theorem notice_edges (p : FactStatus) :
    notice.expected p none = .undetermined ∧
    (p = .established →
      notice.expected p (some 0) = .established ∧
      notice.expected p (some 9) = .established ∧
      notice.expected p (some 10) = .established ∧
      notice.expected p (some 11) = .negated) := by
  cases p <;> decide

theorem no_approval_clock (p : FactStatus) (days : Option Nat) (h : p ≠ .established) :
    notice.expected p days = .undetermined := by
  simp [notice, h]

/-- 对同一笔分立前债权或债务，分别输出该项安排符合例外与不符合例外的状态。 -/
@[legal_model] def settlement :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 24 "4"
       "农村集体经济组织分立前的债权债务，由分立后的农村集体经济组织享有连带债权，承担连带债务，但是农村集体经济组织分立时已经与债权人或者债务人达成清偿债务的书面协议的，从其约定。"
     methods := [.literal]
     conclusion := "须在分立时已与该笔债的相对人达成书面清偿协议，才从约定。不满足时仅排除这一项安排。"
     scopeNote := "限已经分立且该笔债权债务确属分立前的情形。只判断适用依据，协议也可能约定连带。"
     externalFacts := ["所核清偿安排是否在分立时已达成、是否与相应债权人或债务人达成、是否书面。每次只核一项安排，所有安排合并判断见下。"] },
   fun byDivision withCounterparty written =>
     let agreed := byDivision.and (withCounterparty.and written)
     (agreed, agreed.not)⟩

theorem agreement_iff (t c w : FactStatus) :
    settlement.expected t c w = (.established, .negated) ↔
      t = .established ∧ c = .established ∧ w = .established := by
  cases t <;> cases c <;> cases w <;> decide

example : settlement.expected .established .established .undetermined =
    (.undetermined, .undetermined) := by decide

/-- 每项候选清偿安排按时间、相对人、书面形式逐项核对。 -/
@[legal_model] structure Arrangement where
  byDivision : FactStatus
  counterparty : FactStatus
  written : FactStatus

/-- 第一项输出有适用约定，第二项输出按法定连带规则处理。
已找到符合条件的协议即可确认例外，排除例外则必须查全。 -/
@[legal_model] def debtRule :
    LegalModel (FactStatus → List Arrangement → FactStatus × FactStatus) :=
  ⟨{ source := settlement.reading.source
     methods := [.literal]
     conclusion := "逐份核对，不把不同安排的要件拼成一份合格协议。查全且均不合格才适用法定连带规则。"
     scopeNote := "限同一笔分立前债权或债务。多份约定之间的效力和内容另核。"
     externalFacts := ["候选安排是否查全、各项清偿安排的证据。"] },
   fun complete xs =>
     let excluded := FactStatus.all (xs.map fun a =>
       (settlement.expected a.byDivision a.counterparty a.written).2)
     let joint := (if complete = .established then FactStatus.established else .undetermined).and excluded
     (joint.not, joint)⟩

theorem joint_iff (complete : FactStatus) (xs : List Arrangement) :
    (debtRule.expected complete xs).2 = .established ↔
      complete = .established ∧ ∀ a ∈ xs, a.byDivision = .negated ∨
        a.counterparty = .negated ∨ a.written = .negated := by
  have step (a : Arrangement) :
      (settlement.expected a.byDivision a.counterparty a.written).2 = .established ↔
        a.byDivision = .negated ∨ a.counterparty = .negated ∨ a.written = .negated := by
    rcases a with ⟨t, c, w⟩
    cases t <;> cases c <;> cases w <;> decide
  cases complete <;> simp [debtRule, FactStatus.and_eq_established_iff,
    FactStatus.all_eq_established_iff, step]

theorem found_agreement (complete : FactStatus) (xs : List Arrangement) :
    debtRule.expected complete (⟨.established, .established, .established⟩ :: xs) =
      (.established, .negated) := by
  cases complete <;> rfl

example : debtRule.expected .undetermined [] = (.undetermined, .undetermined) := by decide

example : debtRule.expected .established
    [⟨.negated, .established, .established⟩, ⟨.established, .established, .negated⟩] =
    (.negated, .established) := by decide

/-- 分立财产处理的三个要素。后两项分别核是否以清产核资为基础。 -/
@[legal_model] def divisionAccounts :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 24 "1"
       "农村集体经济组织分立的，应当在清产核资的基础上分配财产、分解债权债务。"
     methods := [.literal]
     conclusion := "清产核资后既要据此分配财产，也要据此分解债权债务。"
     scopeNote := "只核分立内部处理步骤，不推断对外免责。"
     externalFacts := ["清产核资、据此分配财产、据此分解债权债务。"] },
   fun inventoried allocated separated => inventoried.and (allocated.and separated)⟩

theorem accounts_iff (i b l a d : FactStatus) :
    (mergerAccounts.expected i b l = .established ↔
      i = .established ∧ b = .established ∧ l = .established) ∧
    (divisionAccounts.expected i a d = .established ↔
      i = .established ∧ a = .established ∧ d = .established) := by
  simp [mergerAccounts, divisionAccounts, FactStatus.and_eq_established_iff]

example : divisionAccounts.expected .established .established .established = .established ∧
    debtRule.expected .established [] = (.negated, .established) := by decide

/-- 同一项财产上核查向成员个人分割财产本身的禁令。 -/
@[legal_model] def partition :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 36 "2"
       "集体财产依法由农村集体经济组织成员集体所有，由农村集体经济组织依法代表成员集体行使所有权，不得分割到成员个人。"
     methods := [.literal]
     conclusion := "成员集体所有的财产本身分割到成员个人，触及本款禁止。"
     scopeNote := "只识别禁止行为的构成，不据阴性结果推断其他处分合法。"
     externalFacts := ["是否为集体财产、是否把财产本身分割到成员个人。"] },
   fun collective personal => collective.and personal⟩

theorem partition_iff (c p : FactStatus) :
    partition.expected c p = .established ↔ c = .established ∧ p = .established := by
  cases c <;> cases p <;> decide

/-- 同一方案可以同时包含两种安排。分别核收益权量化的对象条件与实物或权属分割禁令。 -/
@[legal_model] def sharePlan :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 40 "1"
       "农村集体经济组织可以将集体所有的经营性财产的收益权以份额形式量化到本农村集体经济组织成员，作为其参与集体收益分配的基本依据。"
     methods := [.literal, .systematic]
     supporting := [⟨partition.reading.source, .relatedProvision, "财产本身不得分割到成员个人。"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 40 "2"
       "集体所有的经营性财产包括本法第三十六条第一款第一项中可以依法入市、流转的财产用益物权和第二项、第四项至第七项的财产。", .relatedProvision, "经营性范围由外部据此核实。"⟩]
     conclusion := "集体所有、经营性、量化的是收益权份额且对象为本组织成员，符合本款量化范围。另查财产分割。"
     scopeNote := "仅判断本组织提出的方案是否落入量化范围及是否触及分割禁止，不核表决或分配金额。"
     externalFacts := ["集体所有、经营性属性、以份额量化收益权、受益人为本组织成员、另有财产本身分割到成员个人。"] },
   fun collective operating shares member personal =>
     (collective.and (operating.and (shares.and member)), partition.expected collective personal)⟩

theorem quantification_iff (c o s m p : FactStatus) :
    (sharePlan.expected c o s m p).1 = .established ↔
      c = .established ∧ o = .established ∧ s = .established ∧ m = .established := by
  change FactStatus.and c (o.and (s.and m)) = _ ↔ _
  simp only [FactStatus.and_eq_established_iff]

theorem shares_do_not_override (p : FactStatus) :
    sharePlan.expected .established .established .established .established p =
      (.established, p) := by
  cases p <;> rfl

-- 相邻条款的计算形态相近。逐一锁定主引与辅引，防止改错条号仍能通过计算测试。
example :
    ([requirements.reading, clauses.reading, alternative.reading, mergerAccounts.reading,
      merger.reading, division.reading, notice.reading, settlement.reading,
      divisionAccounts.reading, partition.reading, sharePlan.reading].map
      (fun r => (r.source.provision.article, r.source.provision.paragraph))) =
    [(19, "1"), (20, "1"), (32, "1"), (23, "1"), (23, "2"), (24, "2"),
     (23, "3"), (24, "4"), (24, "1"), (36, "2"), (40, "1")] := by decide

example :
    ([requirements.reading, clauses.reading, notice.reading, sharePlan.reading].map
      (fun r => r.supporting.map fun s =>
        (s.source.provision.article, s.source.provision.paragraph))) =
    [[(19, "1.1"), (19, "1.2"), (19, "1.3"), (19, "1.4"), (19, "1.5")],
     [(20, "1.1"), (20, "1.2"), (20, "1.3"), (20, "1.4"), (20, "1.5"),
      (20, "1.6"), (20, "1.7")], [(24, "3")], [(36, "2"), (40, "2")]] := by decide

end CnLaw.Semantics.CivilCommercial.CollectiveEconomy.FormationAndDivision
