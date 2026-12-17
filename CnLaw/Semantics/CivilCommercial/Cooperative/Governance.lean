import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国农民专业合作社法》成员结构、会议与组织变动
2017-12-27 修订，2018-07-01 施行。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_dcc36bd37f5d461d9a6b92618059b212.html

第12、20条核设立名册，第31、36条核提议与资金使用，第46、47条核债权人通知，
第56、60条核联合社设立与票权。人数为去重计数，日数须先核定起算、顺延和实际行为。
未核定的数量用 none 表示，事实判断用三值，单项不满足不推出行为无效。
-/

namespace CnLaw.Semantics.Cooperative.Governance
open CnLaw CnLaw.Organization

/-- 对给定人数计算最低农民人数。零人时仅给出算术下界。 -/
@[legal_model] def farmerMinimum : LegalModel (Nat → Nat) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 20 "1" "农民专业合作社的成员中，农民至少应当占成员总数的百分之八十。"
     methods := [.literal]
     conclusion := "以全部成员为分母，五分之四向上取整。"
     scopeNote := "人数下界不证明成员资格或设立条件齐备。" },
   fun n => (4 * n + 4) / 5⟩

theorem farmer_cutoff (n f : Nat) :
    farmerMinimum.expected n ≤ f ↔ 4 * n ≤ 5 * f := by
  change (4 * n + 4) / 5 ≤ f ↔ _
  omega

/-- 企业、事业单位和社会组织三类合计的法定上限，不表示名册尚有空位。 -/
@[legal_model] def unitLimit : LegalModel (Nat → Nat) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 20 "2" "成员总数二十人以下的，可以有一个企业、事业单位或者社会组织成员；成员总数超过二十人的，企业、事业单位和社会组织成员不得超过成员总数的百分之五。"
     methods := [.literal]
     conclusion := "以下含本数，超过不含本数。小社可有而非必有一个单位，大社的百分之五向下取整。"
     scopeNote := "只算上限，不认定单位资格。" },
   fun n => if n ≤ 20 then 1 else n / 20⟩

theorem unit_cutoff (n u : Nat) :
    u ≤ unitLimit.expected n ↔ (n ≤ 20 ∧ u ≤ 1) ∨ (20 < n ∧ 20 * u ≤ n) := by
  change u ≤ (if n ≤ 20 then 1 else n / 20) ↔ _
  split <;> omega

/-- 第二个单位要到40人方有名额。此后每满20人多一个。 -/
theorem unit_steps (n k : Nat) (hk : 2 ≤ k) :
    k ≤ unitLimit.expected n ↔ 20 * k ≤ n := by
  rw [unit_cutoff]
  omega

/-- 三类人数互斥，依次为农民、其他个人、三类单位。总数由分项相加，避免重复填报。 -/
@[legal_model] def foundingMembers : LegalModel (Option (Nat × Nat × Nat) → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 12 "1.1" "（一）有五名以上符合本法第十九条、第二十条规定的成员；"
     methods := [.literal, .systematic]
     supporting := [⟨farmerMinimum.reading.source, .relatedProvision, "农民人数下界。"⟩,
                    ⟨unitLimit.reading.source, .relatedProvision, "单位总数上界。"⟩]
     conclusion := "以上含五名，拟列入名册的全体成员须符合第十九条，名册同时满足两项比例限制。"
     scopeNote := "仅第一个设立条件，未核齐人数不作名册结论。"
     externalFacts := ["完整分类计数及全员是否符合第十九条。"] },
   fun counts qualified => match counts with
   | none => .undetermined
   | some (f, p, u) =>
     let n := f + p + u
     if 5 ≤ n ∧ farmerMinimum.expected n ≤ f ∧ u ≤ unitLimit.expected n then qualified
     else .negated⟩

theorem founding_iff (f p u : Nat) (q : FactStatus) :
    foundingMembers.expected (some (f,p,u)) q = .established ↔
      q = .established ∧ 5 ≤ f+p+u ∧ 4 * (p+u) ≤ f ∧
        (u ≤ 1 ∨ 19 * u ≤ f+p) := by
  simp only [foundingMembers, farmer_cutoff, unit_cutoff]
  split <;> simp_all <;> omega

theorem minimum_roster (n : Nat) (q : FactStatus) :
    foundingMembers.expected (some (n,0,0)) q = (if n < 5 then .negated else q) ∧
    foundingMembers.expected none q = .undetermined := by
  simp only [foundingMembers, farmer_cutoff, Nat.zero_le, and_true]
  split <;> split <;> first | rfl | omega

example : foundingMembers.expected (some (4,0,1)) .established = .established ∧
    foundingMembers.expected (some (4,1,1)) .established = .negated := by decide

/-- 第31条第1项。人数对为提议人数和总人数。无法作为名册依据的数据不产生比例结论。 -/
@[legal_model] def proposal : LegalModel (Option (Nat × Nat) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 31 "1.1" "（一）百分之三十以上的成员提议；"
     methods := [.literal]
     conclusion := "按人数而非票数核对，等于百分之三十即足。"
     scopeNote := "总人数须为正，提议者按成员去重。" },
   fun counts => match counts with
   | none => .undetermined
   | some (p,n) =>
     if n = 0 ∨ p > n then .undetermined
     else if 10 * p ≥ 3 * n then .established else .negated⟩

theorem proposal_cutoff (p n : Nat) :
    (proposal.expected (some (p,n)) = .established ↔
      0 < n ∧ p ≤ n ∧ (3 * n + 9) / 10 ≤ p) ∧
    (proposal.expected (some (p,n)) = .undetermined ↔ n = 0 ∨ p > n) := by
  simp only [proposal]
  by_cases h : n = 0 ∨ p > n
  · rw [ite_eq_left h]
    simp only [reduceCtorEq, true_iff, false_iff]
    omega
  · rw [ite_eq_right h]
    split <;> simp <;> omega

@[legal_model] def extraordinary : LegalModel (Option (Nat × Nat) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 31 "1" "有下列情形之一的，应当在二十日内召开临时成员大会："
     methods := [.literal]
     supporting := [⟨proposal.reading.source, .relatedProvision, "成员提议。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 31 "1.2" "（二）执行监事或者监事会提议；",
         .relatedProvision, "监督机构提议。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 31 "1.3" "（三）章程规定的其他情形。",
         .relatedProvision, "章程事由。"⟩]
     conclusion := "三项任一成立就触发召开义务，人数资料不足不妨碍其他独立事由成立。"
     scopeNote := "仅判断临时会议的触发。"
     externalFacts := ["成员提议计数、执行监事或监事会是否提议、章程其他情形是否发生。"] },
   fun counts supervisor charter => ((proposal.expected counts).or supervisor).or charter⟩

theorem trigger_iff (c : Option (Nat × Nat)) (s a : FactStatus) :
    (extraordinary.expected c s a = .established ↔
      proposal.expected c = .established ∨ s = .established ∨ a = .established) ∧
    (extraordinary.expected c s a = .negated ↔
      proposal.expected c = .negated ∧ s = .negated ∧ a = .negated) := by
  change (((proposal.expected c).or s).or a = _ ↔ _) ∧ (((proposal.expected c).or s).or a = _ ↔ _)
  cases proposal.expected c <;> cases s <;> cases a <;> decide

theorem missing_count (s a : FactStatus) :
    extraordinary.expected none s a =
      (if s = .established ∨ a = .established then .established else .undetermined) := by
  cases s <;> cases a <;> decide


/-- 只查已触发且实际召开的会议。计入日数从本次事由发生算至召开。 -/
@[legal_model] def meetingTime : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := extraordinary.reading.source
     methods := [.literal]
     conclusion := "二十日内含第二十日，发出开会通知不能替代召开。"
     scopeNote := "同日可计零日。多事由各自核定起点，未核定计入日数则待定。" },
   fun days => match days with
   | none => .undetermined
   | some d => .ofBool (decide (d ≤ 20))⟩

theorem meeting_window (d : Option Nat) :
    meetingTime.expected d = (match d with
      | none => .undetermined
      | some n => if n < 21 then .established else .negated) := by
  cases d with
  | none => rfl
  | some n =>
    by_cases h : n ≤ 20
    · simp [meetingTime, h, show n < 21 by omega, FactStatus.ofBool]
    · simp [meetingTime, h, show ¬ n < 21 by omega, FactStatus.ofBool]

/-- 对已经查明的本社资金外借或以本社资产为他人担保，先独立核对授权条件。 -/
@[legal_model] def authorizationFault : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 36 "1.2" "（二）违反章程规定或者未经成员大会同意，将本社资金借贷给他人或者以本社资产为他人提供担保；"
     methods := [.literal]
     conclusion := "违反章程或欠缺成员大会同意，任一即满足本项的授权瑕疵条件。"
     scopeNote := "限本项两种交易，不判断合同效力。"
     externalFacts := ["是否违反章程、是否经成员大会同意。"] },
   fun breach consent => breach.or consent.not⟩

@[legal_model] def prohibited : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 36 "1" "农民专业合作社的理事长、理事和管理人员不得有下列行为："
     methods := [.literal]
     supporting := [⟨authorizationFault.reading.source, .relatedProvision, "第二项的交易和授权条件。"⟩]
     conclusion := "对已确认的理事长、理事或管理人员适用第二项。"
     scopeNote := "主体不符或身份待核均不作本项判断，不推断其他禁止或赔偿责任。" },
   fun covered breach consent =>
     if covered = .established then authorizationFault.expected breach consent else .undetermined⟩

theorem prohibition_iff (r b c : FactStatus) :
    (prohibited.expected r b c = .established ↔
      r = .established ∧ (b = .established ∨ c = .negated)) ∧
    (prohibited.expected r b c = .negated ↔
      r = .established ∧ b = .negated ∧ c = .established) := by
  cases r <;> cases b <;> cases c <;> decide

/-- 每次查一名债权人，输入为合并决议作出至通知的计入日数。 -/
@[legal_model] def mergerNotice : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 46 "1" "农民专业合作社合并，应当自合并决议作出之日起十日内通知债权人。"
     methods := [.literal]
     conclusion := "合并决议作出后十日内包含第十日。"
     scopeNote := "仅核实际通知的及时性，计入日数未定时待核。" },
   fun days => match days with
   | none => .undetermined
   | some d => .ofBool (decide (d ≤ 10))⟩

/-- 对已确定的合并后存续或新设组织，分查各方债权与债务是否均已承继。 -/
@[legal_model] def succession : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 46 "1" "合并各方的债权、债务应当由合并后存续或者新设的组织承继。"
     methods := [.literal]
     conclusion := "债权和债务均须承继，及时通知不能替代承继。"
     scopeNote := "仅查是否符合承继要求，不以通知情况决定债务转移。" },
   fun rights debts => rights.and debts⟩

theorem merger_duties (n : Nat) (r d : FactStatus) :
    (mergerNotice.expected (some n)).and (succession.expected r d) = .established ↔
      n < 11 ∧ r = .established ∧ d = .established := by
  rw [FactStatus.and_eq_established_iff]
  by_cases h : n ≤ 10
  · simp [mergerNotice, succession, h, show n < 11 by omega, FactStatus.ofBool,
      FactStatus.and_eq_established_iff]
  · simp [mergerNotice, h, show ¬ n < 11 by omega, FactStatus.ofBool]

/-- 分立后的组织对分立前债务是否适用本条连带责任。 -/
@[legal_model] def jointDebt : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 47 "1" "分立前的债务由分立后的组织承担连带责任。但是，在分立前与债权人就债务清偿达成的书面协议另有约定的除外。"
     methods := [.literal]
     conclusion := "同一清偿协议须在分立前达成、采用书面且另有约定，方排除本条默认规则。"
     scopeNote := "限已核的分立前债务，就唯一候选协议逐项核实，不推论债务消灭。"
     externalFacts := ["是否在分立前与该债权人达成清偿协议、书面形式、是否另有约定。"] },
   fun prior written different => ((prior.and written).and different).not⟩

@[legal_model] def divisionNotice : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 47 "1" "农民专业合作社分立，其财产作相应的分割，并应当自分立决议作出之日起十日内通知债权人。"
     methods := [.literal]
     conclusion := "分立决议作出后第十日仍合限，债务约定不改变通知期限。"
     scopeNote := "仅核实际通知的及时性，不判断财产分割。计入日数未定时待核。" },
   fun days => match days with
   | none => .undetermined
   | some d => .ofBool (decide (d ≤ 10))⟩

theorem notice_windows (d : Option Nat) :
    let result : FactStatus := match d with
      | none => .undetermined
      | some n => if n < 11 then .established else .negated
    mergerNotice.expected d = result ∧ divisionNotice.expected d = result := by
  cases d with
  | none => exact ⟨rfl, rfl⟩
  | some n =>
    by_cases h : n ≤ 10
    · simp [mergerNotice, divisionNotice, h, show n < 11 by omega, FactStatus.ofBool]
    · simp [mergerNotice, divisionNotice, h, show ¬ n < 11 by omega, FactStatus.ofBool]

theorem debt_exception (p w a : FactStatus) :
    (jointDebt.expected p w a = .negated ↔
      p = .established ∧ w = .established ∧ a = .established) ∧
    (jointDebt.expected p w a = .established ↔
      p = .negated ∨ w = .negated ∨ a = .negated) := by
  cases p <;> cases w <;> cases a <;> decide


/-- 已核为农民专业合作社的发起者数量和自愿性。 -/
@[legal_model] def founders : LegalModel (Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 56 "1" "三个以上的农民专业合作社在自愿的基础上，可以出资设立农民专业合作社联合社。"
     methods := [.literal]
     conclusion := "三个即达到数量下限，仍须自愿。"
     scopeNote := "人数按社计，仅查发起条件。" },
   fun number willing => match number with
   | none => .undetermined
   | some n => if 3 ≤ n then willing else .negated⟩

/-- 联合社的名称、组织机构、住所、全体制定并承认的章程、合章出资分别核定。 -/
@[legal_model] structure UnionTerms where
  name : FactStatus
  organs : FactStatus
  domicile : FactStatus
  commonCharter : FactStatus
  contributions : FactStatus

@[legal_model] def unionFormation : LegalModel (Option Nat → FactStatus → UnionTerms → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 56 "2" "农民专业合作社联合社应当有自己的名称、组织机构和住所，由联合社全体成员制定并承认的章程，以及符合章程规定的成员出资。"
     methods := [.literal, .systematic]
     supporting := [⟨founders.reading.source, .relatedProvision, "发起社数量与自愿性。"⟩]
     conclusion := "合并核对两款，第二款五项均须满足。"
     scopeNote := "不据此推定已登记或取得法人资格。"
     externalFacts := ["发起社数量、自愿性和各项设立材料反映的事实。"] },
   fun n willing t => FactStatus.all [founders.expected n willing, t.name, t.organs,
     t.domicile, t.commonCharter, t.contributions]⟩

theorem founder_threshold (n : Nat) (w : FactStatus) :
    founders.expected (some n) w = (if n < 3 then .negated else w) ∧
    founders.expected none w = .undetermined := by
  constructor
  · change (if 3 ≤ n then w else .negated) = _
    split <;> split <;> first | rfl | omega
  · rfl

theorem formation_iff (n : Nat) (w : FactStatus) (t : UnionTerms) :
    unionFormation.expected (some n) w t = .established ↔
      3 ≤ n ∧ w = .established ∧ t.name = .established ∧ t.organs = .established ∧
      t.domicile = .established ∧ t.commonCharter = .established ∧ t.contributions = .established := by
  simp [unionFormation, FactStatus.all, FactStatus.and_eq_established_iff, founders]
  split <;> simp_all <;> omega

theorem unknown_founders (w : FactStatus) (t : UnionTerms) :
    unionFormation.expected none w t ≠ .established := by
  simp [unionFormation, FactStatus.all, FactStatus.and_eq_established_iff, founders]

/-- 完整票权名册每社一项，记录分配票数而非实际投票数。 -/
@[legal_model] def unionVotes : LegalModel (Option (List Nat) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 60 "1" "农民专业合作社联合社的成员大会选举和表决，实行一社一票。"
     methods := [.literal]
     conclusion := "每一成员社均须分得一票，总票数正确不能抵销个别多票或缺票。"
     scopeNote := "空表或名册不全待核，不按发起社数量推定当前社数，不判断决议通过。"
     externalFacts := ["本次选举或表决中全体成员社逐社去重的票权分配。"] },
   fun roll => match roll with
   | none | some [] => .undetermined
   | some (v :: vs) => .ofBool ((v :: vs).all (· == 1))⟩

theorem each_one (v : Nat) (vs : List Nat) :
    unionVotes.expected (some (v :: vs)) = .established ↔
      ∀ x ∈ v :: vs, x = 1 := by
  change FactStatus.ofBool ((v :: vs).all (· == 1)) = _ ↔ _
  rw [← show ((v :: vs).all (· == 1) = true) ↔ ∀ x ∈ v :: vs, x = 1 by simp]
  cases (v :: vs).all (· == 1) <;> decide

theorem unusable_roll (r : Option (List Nat)) :
    unionVotes.expected r = .undetermined ↔ r = none ∨ r = some [] := by
  match r with
  | none | some [] => decide
  | some (v :: vs) =>
    simp only [unionVotes]
    cases (v :: vs).all (· == 1) <;> simp [FactStatus.ofBool]

theorem equal_total_insufficient (vs : List Nat) :
    (2 :: 0 :: vs).sum = (1 :: 1 :: vs).sum ∧
    unionVotes.expected (some (2 :: 0 :: vs)) = .negated ∧
    unionVotes.expected (some (1 :: 1 :: vs)) = .established ↔
      ∀ x ∈ vs, x = 1 := by
  rw [each_one]
  simp [List.sum_cons, ← Nat.add_assoc, show unionVotes.expected (some (2 :: 0 :: vs)) = .negated by rfl]

-- 数值规则相似时，另核条款定位，防止移到相邻条仍通过算术回归。
example :
    [farmerMinimum.reading.source, unitLimit.reading.source, foundingMembers.reading.source,
     proposal.reading.source, extraordinary.reading.source, authorizationFault.reading.source,
     prohibited.reading.source, mergerNotice.reading.source, succession.reading.source,
     jointDebt.reading.source, divisionNotice.reading.source, founders.reading.source,
     unionFormation.reading.source, unionVotes.reading.source].map
        (fun s => (s.provision.article, s.provision.paragraph)) =
      [(20,"1"), (20,"2"), (12,"1.1"), (31,"1.1"), (31,"1"), (36,"1.2"), (36,"1"),
       (46,"1"), (46,"1"), (47,"1"), (47,"1"), (56,"1"), (56,"2"), (60,"1")] ∧
    extraordinary.reading.supporting.map (fun s =>
      (s.source.provision.article, s.source.provision.paragraph)) =
      [(31,"1.1"), (31,"1.2"), (31,"1.3")] := by decide

end CnLaw.Semantics.Cooperative.Governance
