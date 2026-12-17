import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国海域使用管理法 · 用途、使用金与收回权限
2001-10-27 通过，2002-01-01 施行。外交部所载文本
https://www.mfa.gov.cn/wjb_673085/zzjg_673183/bjhysws_674671/bhflfg/hysyxgfl/202303/P020230313591039690900.pdf

第25条按用途核期限，第30条核提前收回补偿，第35、36条核使用金减免。
第28、46条联查擅改用途和拒不改正，第48条另查按年欠缴后的拒缴。
同一次用海分别核原批准政府与发证政府，不推定二者相同或不同。
事实未核保留未定。各输出只判断所列条款的触发条件，不裁定个案效力。
-/

namespace CnLaw.Semantics.SeaUseRights.Recovery
open CnLaw CnLaw.Organization

/-- 养殖、拆船、旅游娱乐、盐矿、公益、建设工程六档分别配对最高年数。 -/
@[legal_model, legal_non_action] inductive Purpose where
  | aquaculture | breaking | tourism | saltMining | welfare | construction
  deriving DecidableEq

@[legal_model] def limits : LegalModel (List (Purpose × Nat)) :=
  ⟨{ source := ⟨⟨.registered "cn_07_013", "2002-01-01", 25, "1"⟩, "海域使用权最高期限，按照下列用途确定："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_07_013", "2002-01-01", 25, "1.1"⟩, "（一）养殖用海十五年；"⟩, .relatedProvision, "第1项。"⟩,
       ⟨⟨⟨.registered "cn_07_013", "2002-01-01", 25, "1.2"⟩, "（二）拆船用海二十年；"⟩, .relatedProvision, "第2项。"⟩,
       ⟨⟨⟨.registered "cn_07_013", "2002-01-01", 25, "1.3"⟩, "（三）旅游、娱乐用海二十五年；"⟩, .relatedProvision, "第3项。"⟩,
       ⟨⟨⟨.registered "cn_07_013", "2002-01-01", 25, "1.4"⟩, "（四）盐业、矿业用海三十年；"⟩, .relatedProvision, "第4项。"⟩,
       ⟨⟨⟨.registered "cn_07_013", "2002-01-01", 25, "1.5"⟩, "（五）公益事业用海四十年；"⟩, .relatedProvision, "第5项。"⟩,
       ⟨⟨⟨.registered "cn_07_013", "2002-01-01", 25, "1.6"⟩, "（六）港口、修造船厂等建设工程用海五十年。"⟩, .relatedProvision, "第6项。"⟩]
     conclusion := "养殖、拆船、旅游娱乐、盐矿、公益、建设工程六档分别配对最高年数。"
     scopeNote := "按印刷项分类，等字所及同类用途另核，不据示例封闭范围。" },
   [(.aquaculture, 15), (.breaking, 20), (.tourism, 25), (.saltMining, 30), (.welfare, 40), (.construction, 50)]⟩

@[legal_model] def limitsTerms : LegalModel.EnumerationMapping limits :=
  { entries := [
      ("养殖用海十五年", [(.aquaculture, 15)]),
      ("拆船用海二十年", [(.breaking, 20)]),
      ("旅游、娱乐用海二十五年", [(.tourism, 25)]),
      ("盐业、矿业用海三十年", [(.saltMining, 30)]),
      ("公益事业用海四十年", [(.welfare, 40)]),
      ("港口、修造船厂等建设工程用海五十年", [(.construction, 50)])] }

/-- 以核定的年数分子和正分母比较，未知用途或期限不能确定是否超限。 -/
@[legal_model] def withinLimit :
    LegalModel (Option Purpose → Option (Nat × {d : Nat // 0 < d}) → FactStatus) :=
  ⟨{ limits.reading with
     conclusion := "最高包括本数。按核定年数交叉相乘，不截去不足一年部分。"
     scopeNote := "只判断有无超过上限，零也未超过，不表示可批准零年。"
     externalFacts := ["适用的用途档及准确年数。混合用途未定档时不自行选择最长档。"] },
   fun purpose years => match purpose, years with
   | some k, some (n, d) => .ofBool (limits.expected.any fun p =>
       decide (k = p.1 ∧ n ≤ p.2 * d.val))
   | _, _ => .undetermined⟩

theorem limit_iff (k : Purpose) (n d : Nat) (hd : 0 < d) :
    withinLimit.expected (some k) (some (n, ⟨d, hd⟩)) = .established ↔
    n ≤ (match k with
      | .aquaculture => 15 | .breaking => 20 | .tourism => 25
      | .saltMining => 30 | .welfare => 40 | .construction => 50) * d := by
  cases k <;> simp [withinLimit, limits, FactStatus.ofBool] <;> split <;> simp_all

theorem limit_edges (k : Purpose) (d : Nat) (hd : 0 < d) :
    let n := (match k with
      | .aquaculture => 15 | .breaking => 20 | .tourism => 25
      | .saltMining => 30 | .welfare => 40 | .construction => 50) * d
    let test := fun x => withinLimit.expected (some k) (some (x, ⟨d, hd⟩))
    test 0 = .established ∧ test (n - 1) = .established ∧
      test n = .established ∧ test (n + 1) = .negated := by
  cases k <;> simp [withinLimit, limits, FactStatus.ofBool, Nat.not_succ_le_self]

theorem missing_limit (k : Option Purpose) (y : Option (Nat × {d : Nat // 0 < d})) :
    withinLimit.expected k none = .undetermined ∧
    withinLimit.expected none y = .undetermined := by
  cases k <;> exact ⟨rfl, rfl⟩

/-- 原批准政府的收回事由。事实是需要，并非已经作出收回决定。 -/
@[legal_model] def grounds : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_013", "2002-01-01", 30, "1"⟩, "因公共利益或者国家安全的需要，原批准用海的人民政府可以依法收回海域使用权。"⟩
     methods := [.literal]
     conclusion := "两项需要择一即可具备本款事由。"
     scopeNote := "只核原批准用海的人民政府可以依法收回的事由，不替代程序审查。" },
   fun interest security => interest.or security⟩

/-- 以到期日为零，负数表示实际收回在期满前，日期关系未核为 none。 -/
@[legal_model] def compensation :
    LegalModel (FactStatus → FactStatus → FactStatus → Option Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_013", "2002-01-01", 30, "2"⟩, "依照前款规定在海域使用权期满前提前收回海域使用权的，对海域使用权人应当给予相应的补偿。"⟩
     supporting := [⟨grounds.reading.source, .relatedProvision, "主体与收回事由。"⟩]
     methods := [.systematic]
     conclusion := "原批准政府基于前款事由依法实际收回且早于期满才触发本款补偿。"
     scopeNote := "非该机关或收回合法性未确认时留待复核。相应补偿的数额另核。"
     externalFacts := ["两项需要、实际收回的机关是否为原批准政府、程序是否合法（事由另核）、收回日相对期满日的日差。"] },
   fun p s lawful offset =>
     if lawful = .established then
       (grounds.expected p s).and (match offset with
         | none => .undetermined
         | some n => .ofBool (decide (n < 0)))
     else .undetermined⟩

theorem compensation_iff (p s a : FactStatus) (n : Int) :
    compensation.expected p s a (some n) = .established ↔
      a = .established ∧ (p = .established ∨ s = .established) ∧ n < 0 := by
  by_cases h : n < 0 <;> cases p <;> cases s <;> cases a <;>
    simp [compensation, h, FactStatus.and_eq_established_iff, FactStatus.ofBool] <;> decide

theorem early_only (p s : FactStatus) (h : grounds.expected p s = .established) :
    let test := compensation.expected p s .established
    test (some (-1)) = .established ∧ test (some 0) = .negated ∧
    test (some 1) = .negated ∧ test none = .undetermined := by
  simp [compensation, h, FactStatus.established_and] <;> decide

theorem missing_offset (p s a : FactStatus) :
    compensation.expected p s a none =
      if a = .established ∧ p = .negated ∧ s = .negated then .negated
      else .undetermined := by
  cases a <;> cases p <;> cases s <;> decide

/-- 军事、公务船舶专用码头分别入列，交通基础设施和公益事业两项均受非经营性限制。 -/
@[legal_model, legal_non_action] inductive ExemptUse where
  | military | officialBerth | transport | welfare
  deriving DecidableEq

@[legal_model] def exemptions : LegalModel (List ExemptUse) :=
  ⟨{ source := ⟨⟨.registered "cn_07_013", "2002-01-01", 35, "1"⟩, "下列用海，免缴海域使用金："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_07_013", "2002-01-01", 35, "1.1"⟩, "（一）军事用海；"⟩, .relatedProvision, "第1项。"⟩,
       ⟨⟨⟨.registered "cn_07_013", "2002-01-01", 35, "1.2"⟩, "（二）公务船舶专用码头用海；"⟩, .relatedProvision, "第2项。"⟩,
       ⟨⟨⟨.registered "cn_07_013", "2002-01-01", 35, "1.3"⟩, "（三）非经营性的航道、锚地等交通基础设施用海；"⟩, .relatedProvision, "第3项。"⟩,
       ⟨⟨⟨.registered "cn_07_013", "2002-01-01", 35, "1.4"⟩, "（四）教学、科研、防灾减灾、海难搜救打捞等非经营性公益事业用海。"⟩, .relatedProvision, "第4项。"⟩]
     conclusion := "军事、公务船舶专用码头分别入列，交通基础设施和公益事业两项均受非经营性限制。"
     scopeNote := "按印刷项分类，等字所及同类用途另核，不据示例封闭范围。" },
   [.military, .officialBerth, .transport, .welfare]⟩

@[legal_model] def exemptionsTerms : LegalModel.EnumerationMapping exemptions :=
  { entries := [
      ("军事用海", [.military]),
      ("公务船舶专用码头用海", [.officialBerth]),
      ("非经营性的航道、锚地等交通基础设施用海", [.transport]),
      ("教学、科研、防灾减灾、海难搜救打捞等非经营性公益事业用海", [.welfare])] }

/-- 后两项先核所属用途，再核非经营性。按同一宗用海的事实逐项检查。 -/
@[legal_model] def exempt :
    LegalModel ((ExemptUse → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ exemptions.reading with
     conclusion := "任一项满足即可免缴。非经营性修饰第三和第四项，包括等字所及用途。"
     externalFacts := ["各用途是否命中（暂不计经营性质）、是否非经营性。"] },
   fun use noncommercial =>
     (use .military).or ((use .officialBerth).or
       (((use .transport).or (use .welfare)).and noncommercial))⟩

theorem exemption_iff (u : ExemptUse → FactStatus) (n : FactStatus) :
    exempt.expected u n = .established ↔
      u .military = .established ∨ u .officialBerth = .established ∨
      ((u .transport = .established ∨ u .welfare = .established) ∧ n = .established) := by
  have either (a b : FactStatus) :
      a.or b = .established ↔ a = .established ∨ b = .established := by
    cases a <;> cases b <;> decide
  simp only [exempt, either, FactStatus.and_eq_established_iff]

example : exempt.expected (fun | .transport => .established | _ => .negated)
    .undetermined = .undetermined := by decide

/-- 公用设施、国家重大建设项目、养殖任一可进入审查范围。 -/
@[legal_model, legal_non_action] inductive EligibleUse where
  | utilities | major | aquaculture
  deriving DecidableEq

@[legal_model] def categories : LegalModel (List EligibleUse) :=
  ⟨{ source := ⟨⟨.registered "cn_07_013", "2002-01-01", 36, "1"⟩, "下列用海，按照国务院财政部门和国务院海洋行政主管部门的规定，经有批准权的人民政府财政部门和海洋行政主管部门审查批准，可以减缴或者免缴海域使用金："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_07_013", "2002-01-01", 36, "1.1"⟩, "（一）公用设施用海；"⟩, .relatedProvision, "第1项。"⟩,
       ⟨⟨⟨.registered "cn_07_013", "2002-01-01", 36, "1.2"⟩, "（二）国家重大建设项目用海；"⟩, .relatedProvision, "第2项。"⟩,
       ⟨⟨⟨.registered "cn_07_013", "2002-01-01", 36, "1.3"⟩, "（三）养殖用海。"⟩, .relatedProvision, "第3项。"⟩]
     conclusion := "公用设施、国家重大建设项目、养殖任一可进入审查范围。"
     scopeNote := "限所列三项，分类由外部核定。" },
   [.utilities, .major, .aquaculture]⟩

@[legal_model] def categoriesTerms : LegalModel.EnumerationMapping categories :=
  { entries := [
      ("公用设施用海", [.utilities]),
      ("国家重大建设项目用海", [.major]),
      ("养殖用海", [.aquaculture])] }

/-- 同一减缴或免缴方案。依规定和两个有权部门的审查批准分别核实。 -/
@[legal_model] def relief :
    LegalModel ((EligibleUse → FactStatus) → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ categories.reading with
     conclusion := "用途入列、符合两部门规定且有权政府财政和海洋行政主管部门均审查批准，才具备相应减免条件。"
     scopeNote := "分别核一项方案，不由减缴批准推出全免。"
     externalFacts := ["用途、是否符合国务院两部门规定、同一方案分别取得有权两部门审查批准。"] },
   fun use rules finance marine =>
     (((use .utilities).or ((use .major).or (use .aquaculture))).and rules).and
       (finance.and marine)⟩

theorem relief_iff (u : EligibleUse → FactStatus) (r f m : FactStatus) :
    relief.expected u r f m = .established ↔
      ((u .utilities = .established ∨ u .major = .established ∨
        u .aquaculture = .established) ∧ r = .established) ∧
      f = .established ∧ m = .established := by
  have either (a b : FactStatus) :
      a.or b = .established ↔ a = .established ∨ b = .established := by
    cases a <;> cases b <;> decide
  simp only [relief, either, FactStatus.and_eq_established_iff]

/-- 单属养殖且不具任何第35条资格。仅缺海洋部门批准时不能推出减免。 -/
theorem aquaculture_review (n m : FactStatus) :
    exempt.expected (fun _ => .negated) n = .negated ∧
    relief.expected (fun | .aquaculture => .established | _ => .negated)
      .established .established m = m := by
  cases n <;> cases m <;> decide

/-- 权利人实际改变已批准用途且欠缺合法授权。 -/
@[legal_model] def unauthorizedChange (changed unauthorized : FactStatus) : FactStatus :=
  changed.and unauthorized

/-- 确需改变用途时，核报批的区划前提和去向。
违反禁止擅改的判断另看是否已实际改变、是否未经授权。 -/
@[legal_model] def change :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_013", "2002-01-01", 28, "1"⟩, "海域使用权人不得擅自改变经批准的海域用途；确需改变的，应当在符合海洋功能区划的前提下，报原批准用海的人民政府批准。"⟩
     methods := [.literal]
     conclusion := "确需改变且符合区划应报原批准政府。提交与批准分开，已擅自变更另判。"
     scopeNote := "前项仅核确需改变情形下的区划与报批合规，后项核擅改。区划不明不自动认定擅改。"
     externalFacts := ["确需改变、符合区划、已报原批准政府、实际改变、改变时欠缺合法授权。"] },
   fun necessary zoning reported changed unauthorized =>
     (if necessary = .established then zoning.and reported else .undetermined,
      unauthorizedChange changed unauthorized)⟩

theorem reporting_iff (n z r c u : FactStatus) :
    (change.expected n z r c u).1 = .established ↔
      n = .established ∧ z = .established ∧ r = .established := by
  cases n <;> simp [change, FactStatus.and_eq_established_iff]

/-- 报批合规与实际擅改可以并存，不能把已报当作获准。 -/
theorem report_without_authority (z r : FactStatus) :
    change.expected .established z r .established .established =
      (z.and r, .established) ∧
    change.expected .established z r .established .undetermined =
      (z.and r, .undetermined) := by
  exact ⟨rfl, rfl⟩

/-- 第一分量是责令限期改正、没收违法所得及并处罚款的共同条件。
第二分量是发证政府注销证书并收回的条件。 -/
@[legal_model] def misuse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_013", "2002-01-01", 46, "1"⟩, "违反本法第二十八条规定，擅自改变海域用途的，责令限期改正，没收违法所得，并处非法改变海域用途的期间内该海域面积应缴纳的海域使用金五倍以上十五倍以下的罚款；对拒不改正的，由颁发海域使用权证书的人民政府注销海域使用权证书，收回海域使用权。"⟩
     supporting := [⟨change.reading.source, .relatedProvision, "擅改已批准用途。"⟩]
     methods := [.systematic]
     conclusion := "擅改触发初次处理。注销并收回还须拒不改正，决定主体为发证政府。"
     scopeNote := "第二分量判断所查机关的处理条件，非发证政府时待核，不等于免除责任。"
     externalFacts := ["实际改变、欠缺合法授权、拒不改正、所查机关是发证政府。"] },
   fun changed unauthorized refusal issuer =>
     let violation := unauthorizedChange changed unauthorized
     (violation, if issuer = .established then violation.and refusal else .undetermined)⟩

theorem misuse_stages (c u r i : FactStatus) :
    let result := misuse.expected c u r i
    (result.1 = .established ↔ c = .established ∧ u = .established) ∧
    (result.2 = .established ↔ i = .established ∧
      (c = .established ∧ u = .established) ∧ r = .established) := by
  cases i <;> simp [misuse, unauthorizedChange, FactStatus.and_eq_established_iff]

/-- 只核倍数算术。基数是非法改变期间该面积应缴使用金（分），不以实缴额代替。 -/
@[legal_model] def fineBand : LegalModel (Option Nat → Nat → FactStatus) :=
  ⟨{ misuse.reading with
     conclusion := "以上、以下均含本数，两个界限同时满足才落入倍数区间。"
     scopeNote := "区间命中不证明应处罚。零基数退化为零点，不据此裁定零元处罚合法。"
     externalFacts := ["依法核定的应缴基数、待核金额，单位为分。"] },
   fun base amount => match base with
   | none => .undetermined
   | some b => .ofBool (decide (5 * b ≤ amount ∧ amount ≤ 15 * b))⟩

theorem band_iff (b a : Nat) :
    fineBand.expected (some b) a = .established ↔ 5 * b ≤ a ∧ a ≤ 15 * b := by
  simp [fineBand, FactStatus.ofBool]
  split <;> simp_all

theorem band_edges (b : Nat) (h : 0 < b) :
    let test := fineBand.expected (some b)
    test (5*b - 1) = .negated ∧ test (5*b) = .established ∧
      test (5*b + 1) = .established ∧ test (15*b - 1) = .established ∧
      test (15*b) = .established ∧ test (15*b + 1) = .negated := by
  simp [fineBand, FactStatus.ofBool, show ¬ 5*b ≤ 5*b-1 by omega,
    show 5*b ≤ 15*b by omega, show 5*b+1 ≤ 15*b by omega,
    show 5*b ≤ 15*b-1 by omega, show ¬ 15*b+1 ≤ 15*b by omega]

theorem missing_or_zero (a : Nat) :
    fineBand.expected none a = .undetermined ∧
    (fineBand.expected (some 0) a = .established ↔ a = 0) := by
  rw [band_iff]
  exact ⟨rfl, by omega⟩

/-- 按年缴纳的海域使用权人，分别核实缴纳方式和当期欠缴事实。
拒缴查限期内的事实，不能改写成期限届满后的事实。 -/
@[legal_model] def arrears :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_013", "2002-01-01", 48, "1"⟩, "违反本法规定，按年度逐年缴纳海域使用金的海域使用权人不按期缴纳海域使用金的，限期缴纳；在限期内仍拒不缴纳的，由颁发海域使用权证书的人民政府注销海域使用权证书，收回海域使用权。"⟩
     methods := [.literal]
     conclusion := "按年缴纳者违规欠缴触发限期缴纳。发证政府注销并收回还须已限期且在限期内仍拒缴。"
     scopeNote := "只判本条路径。非按年缴纳权利人、非发证政府或无违规欠缴或无实际限期却记载期内拒缴，相关判断待核。"
     externalFacts := ["按年缴纳的权利人、违反本法未按期缴纳、已责令限期缴纳、限期内仍拒缴、所查机关为发证政府。"] },
   fun annual defaulted ordered refused issuer =>
     if annual = .established then
       (defaulted, if issuer = .established then
         if (ordered = .negated ∨ defaulted = .negated) ∧ refused = .established then .undetermined
         else (defaulted.and ordered).and refused
       else .undetermined)
     else (.undetermined, .undetermined)⟩

theorem arrears_stages (a d o r i : FactStatus) :
    let result := arrears.expected a d o r i
    (result.1 = .established ↔ a = .established ∧ d = .established) ∧
    (result.2 = .established ↔ a = .established ∧ i = .established ∧
      (d = .established ∧ o = .established) ∧ r = .established) := by
  cases a <;> cases i <;> simp [arrears]
  cases d <;> cases o <;> cases r <;> decide

theorem no_order (d i : FactStatus) :
    (arrears.expected .established d .negated .established i).2 = .undetermined := by
  cases d <;> cases i <;> rfl

/-- 即使两种违规和拒绝事实都核实，仍须分别核实发证机关身份。 -/
theorem issuer_required (i : FactStatus) (h : i ≠ .established) :
    misuse.expected .established .established .established i = (.established, .undetermined) ∧
    arrears.expected .established .established .established .established i =
      (.established, .undetermined) := by
  cases i <;> simp_all [misuse, arrears] <;> rfl

-- 条号变化不影响数值计算，另核各款位置和明列项。
example :
    let position := fun (r : Interpretation.Reading LawSource.SourceText) =>
      (r.source.provision.article, r.source.provision.paragraph)
    let items := fun (r : Interpretation.Reading LawSource.SourceText) =>
      r.supporting.map fun x => (x.source.provision.article, x.source.provision.paragraph)
    [limits.reading, change.reading, grounds.reading, compensation.reading,
      exemptions.reading, categories.reading, misuse.reading, arrears.reading].map position =
      [(25,"1"), (28,"1"), (30,"1"), (30,"2"), (35,"1"), (36,"1"), (46,"1"), (48,"1")] ∧
    items limits.reading = [(25,"1.1"), (25,"1.2"), (25,"1.3"), (25,"1.4"),
      (25,"1.5"), (25,"1.6")] ∧
    items exemptions.reading = [(35,"1.1"), (35,"1.2"), (35,"1.3"), (35,"1.4")] ∧
    items categories.reading = [(36,"1.1"), (36,"1.2"), (36,"1.3")] := by decide

end CnLaw.Semantics.SeaUseRights.Recovery
