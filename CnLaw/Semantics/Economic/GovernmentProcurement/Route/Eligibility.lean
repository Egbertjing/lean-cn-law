-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Route.Organization

namespace RuleGauge.Route

/-- Amount per administrative fine in RMB yuan; supplied sector threshold
    is 0 if no qualifying specific provision. 财库〔2022〕3号. -/
@[legal_model] def largeFine (sector fine : Nat) : Bool := max 2000000 sector ≤ fine

theorem fine_iff (sector fine : Nat) :
    largeFine sector fine = true ↔ 2000000 ≤ fine ∧ sector ≤ fine := by
  simp [largeFine]
  omega

theorem higher_threshold_restricts {a b fine : Nat} (h : a ≤ b)
    (ok : largeFine b fine = true) : largeFine a fine = true := by
  rw [fine_iff] at ok ⊢
  exact ⟨ok.1, Nat.le_trans h ok.2⟩

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Penalty where
  | criminal | suspended | licenseRevoked | fine (yuan sector : Nat) | otherMajor
  deriving Repr, Inhabited

@[legal_model] def Penalty.major : Penalty → Bool
  | .fine yuan sector => largeFine sector yuan
  | _ => true

@[legal_model] structure Supplier where
  id : Nat
  head : Nat
  directlyControlsOrManages : List Nat
  projectDesignOrOversight : Bool
  civil : Bool
  credit : Bool
  accounting : Bool
  equipment : Bool
  skills : Bool
  tax : Bool
  insurance : Bool
  otherLegal : Bool
  barredUntil : Option Nat
  independentPenalties3y : List Penalty
  deriving Repr, Inhabited

/-- endExclusive is the first day no longer prohibited. Penalties concern
    illegal business operations in the statutory lookback, independently
    disqualifying even after an unrelated ban has ended. -/
@[legal_model] def Supplier.basic (s : Supplier) (today : Nat) : Bool :=
  s.civil && s.credit && s.accounting && s.equipment && s.skills && s.tax &&
  s.insurance && s.otherLegal && !(s.barredUntil.any (today < ·)) &&
  !(s.independentPenalties3y.any Penalty.major)

theorem expired_restores (s : Supplier) (today stop : Nat) (h : stop ≤ today) :
    ({s with barredUntil := some stop}).basic today =
      ({s with barredUntil := none}).basic today := by
  simp [Supplier.basic, Nat.not_lt.mpr h]

theorem ban_blocks (s : Supplier) (today stop : Nat) (h : today < stop) :
    ({s with barredUntil := some stop}).basic today = false := by
  simp [Supplier.basic, h]

theorem independent_record_blocks (s : Supplier) (today : Nat)
    (p : Penalty) (m : p ∈ s.independentPenalties3y) (h : p.major = true) :
    s.basic today = false := by
  have h' : s.independentPenalties3y.any Penalty.major = true :=
    List.any_eq_true.mpr ⟨p, m, h⟩
  simp [Supplier.basic, h']

@[legal_model] structure Evidence where
  identity : Bool
  finance : Bool
  tax : Bool
  insurance : Bool
  resources : Bool
  declaration3y : Bool
  statutory : Bool
  specialProofOrExplanation : Bool
  deriving Inhabited, Repr

@[legal_model] def Evidence.present (e : Evidence) (special : Bool) : Bool :=
  e.identity && e.finance && e.tax && e.insurance && e.resources && e.declaration3y &&
    e.statutory && (!special || e.specialProofOrExplanation)

theorem special_evidence (e : Evidence) :
    e.present true = true ↔ e.present false = true ∧ e.specialProofOrExplanation = true := by
  simp [Evidence.present]

@[legal_model] structure Restriction where
  unequalInformation : Bool
  illSuited : Bool
  unrelated : Bool
  targeted : Bool
  localOrIndustryAwardsOrPerformance : Bool
  unequalStandards : Bool
  designatedPatentBrandOrSupplier : Bool
  unlawfulFormOrLocation : Bool
  otherUnreasonable : Bool
  deriving Inhabited, Repr

@[legal_model] def Restriction.discriminates (r : Restriction) : Bool :=
  r.unequalInformation || r.illSuited || r.unrelated || r.targeted ||
  r.localOrIndustryAwardsOrPerformance || r.unequalStandards ||
  r.designatedPatentBrandOrSupplier || r.unlawfulFormOrLocation || r.otherUnreasonable

theorem unrelated_blocks (r : Restriction) :
    ({r with unrelated := true}).discriminates = true := by
  simp [Restriction.discriminates]

@[legal_model] def preNotice (media names needs qualifications timePlace : Bool) (workingDays : Nat) : Bool :=
  media && names && needs && qualifications && timePlace && 5 ≤ workingDays

/-- GPR 21 第2–3款：已预审的评审阶段可不再审资格；预审合格者在评审阶段资格变化的，
应当通知采购人和采购代理机构。`hasAgent = false` 表示采购人自行组织预审（第1款），
本来没有代理机构，通知采购人即可（同 `Contest.failedNotice` 的 `hasAgency`）。 -/
@[legal_model] def recheck (prescreened qualified changed hasAgent notifiedBuyer notifiedAgent reviewed : Bool) :
    Bool :=
  (prescreened || reviewed) &&
    (!(prescreened && qualified && changed) || (notifiedBuyer && (!hasAgent || notifiedAgent)))

theorem change_duty (h a b r : Bool) :
    recheck true true true h a b r = true ↔ a = true ∧ (h = true → b = true) := by
  cases h <;> simp [recheck]

/-- 反向检验：采购人自行预审、供应商已通知采购人，合规（修复前因未通知代理机构判不合规）；
有代理机构时仍须两方都通知。 -/
theorem self_prequal_buyer_suffices (r : Bool) :
    recheck true true true false true false r = true ∧
      recheck true true true true true false r = false := by
  simp [recheck]

/-- Pairwise prohibition for different suppliers in one contract only.
    It is never waived by the prior-service exception for sole sourcing. -/
@[legal_model] def related (a b : Supplier) : Bool :=
  a.id != b.id && (a.head == b.head || a.directlyControlsOrManages.contains b.id ||
    b.directlyControlsOrManages.contains a.id)

theorem related_symm (a b : Supplier) : related a b = related b a := by
  simp [related, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
  <;> grind

@[legal_model] def Supplier.independent (s : Supplier) (sole : Bool) (roster : List Supplier) : Bool :=
  (sole || !s.projectDesignOrOversight) && !roster.any (related s)

theorem relatives_block (s t : Supplier) (sole : Bool) (xs : List Supplier)
    (mem : t ∈ xs) (h : related s t = true) : s.independent sole xs = false := by
  have a : xs.any (related s) = true := List.any_eq_true.mpr ⟨t, mem, h⟩
  simp [Supplier.independent, a]

theorem prior_service_only (s : Supplier) (xs : List Supplier)
    (h : s.projectDesignOrOversight = true) :
    s.independent false xs = false ∧
      (s.independent true xs = true ↔ ∀ t ∈ xs, related s t = false) := by
  simp [Supplier.independent, h]

/-- A team supplies a single bid. 'elsewhere' is all participant IDs of
    other bids on that same contract, including single bidders. -/
@[legal_model] def teamOK (today : Nat) (team : List Supplier) (elsewhere : List Nat)
    (agreement assigned duties : Bool) : Bool :=
  2 ≤ team.length && agreement && assigned && duties &&
  decide (team.map Supplier.id).Nodup &&
  team.all (fun m => m.basic today && !elsewhere.contains m.id)

theorem member_mandatory {day : Nat} {team : List Supplier} {others : List Nat} {a w d : Bool}
    (h : teamOK day team others a w d = true) (s : Supplier) (m : s ∈ team) :
    s.basic day = true ∧ s.id ∉ others := by
  simp only [teamOK, Bool.and_eq_true, List.all_eq_true] at h
  simpa using h.2 s m

@[legal_model] structure Credential where
  work : Nat
  category : Nat
  strength : Nat
  deriving Repr, Inhabited

/-- Normalized strength increases with qualification; printed rank numbers
    must be converted first. Empty groups remain unknown. -/
@[legal_model] def grade (work category : Nat) (xs : List Credential) : Option Nat :=
  match xs with
  | [] => none
  | c :: cs =>
    let tail := grade work category cs
    if c.work = work ∧ c.category = category then
      some (min c.strength (tail.getD c.strength))
    else tail

theorem grade_empty_iff (w k : Nat) (xs : List Credential) :
    grade w k xs = none ↔ ∀ c ∈ xs, c.work ≠ w ∨ c.category ≠ k := by
  induction xs with
  | nil => simp [grade]
  | cons c cs ih =>
    simp only [grade, List.forall_mem_cons]
    split <;> grind

theorem grade_no_higher (w k : Nat) (xs : List Credential) (s : Nat)
    (h : grade w k xs = some s) :
    ∀ c ∈ xs, c.work = w → c.category = k → s ≤ c.strength := by
  induction xs generalizing s with
  | nil => simp [grade] at h
  | cons c cs ih =>
    rw [List.forall_mem_cons]
    simp only [grade] at h
    split at h
    · cases g : grade w k cs with
      | none =>
        have m := (grade_empty_iff w k cs).mp g
        simp [g] at h
        grind
      | some n =>
        have m := ih n g
        simp [g] at h
        grind
    · have m := ih s h
      grind

theorem grade_attained (w k : Nat) (xs : List Credential) (s : Nat)
    (h : grade w k xs = some s) :
    ∃ c ∈ xs, c.work = w ∧ c.category = k ∧ c.strength = s := by
  induction xs generalizing s with
  | nil => simp [grade] at h
  | cons c cs ih =>
    simp only [grade] at h
    split at h
    · cases g : grade w k cs with
      | none => simp [g] at h; exact ⟨c, by simp, by grind⟩
      | some n =>
        obtain ⟨d, md, hd⟩ := ih n g
        simp [g] at h
        by_cases l : c.strength ≤ n
        · exact ⟨c, by simp, by grind⟩
        · exact ⟨d, List.mem_cons_of_mem _ md, by grind⟩
    · obtain ⟨d, md, hd⟩ := ih s h
      exact ⟨d, List.mem_cons_of_mem _ md, hd⟩


@[legal_model] def admitted (s : Supplier) (day : Nat) (e : Evidence) (special meetsSpecial : Bool)
    (r : Restriction) (sole : Bool) (roster : List Supplier) : Bool :=
  s.basic day && e.present special && (!special || meetsSpecial) &&
    !r.discriminates && s.independent sole roster

theorem no_paper_cure (s : Supplier) (day : Nat) (e : Evidence) (p q : Bool)
    (r : Restriction) (sole : Bool) (roster : List Supplier) (h : s.basic day = false) :
    admitted s day e p q r sole roster = false := by simp [admitted,h]

@[legal_model] def teamContract (allSigned jointLiability : Bool) : Bool := allSigned && jointLiability

theorem grade_permute {xs ys : List Credential} (h : xs.Perm ys) (w k : Nat) :
    grade w k xs = grade w k ys := by
  cases hx : grade w k xs with
  | none =>
    symm
    rw [grade_empty_iff] at hx ⊢
    exact fun c m => hx c (h.mem_iff.mpr m)
  | some x =>
    obtain ⟨a,ma,hw,hk,ha⟩ := grade_attained w k xs x hx
    cases hy : grade w k ys with
    | none =>
      have bad := (grade_empty_iff w k ys).mp hy a (h.mem_iff.mp ma)
      grind
    | some y =>
      obtain ⟨b,mb,hw',hk',hb⟩ := grade_attained w k ys y hy
      have xy := grade_no_higher w k xs x hx b (h.mem_iff.mpr mb) hw' hk'
      have yx := grade_no_higher w k ys y hy a (h.mem_iff.mp ma) hw hk
      grind

end RuleGauge.Route

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Route.Eligibility

@[legal_model] def ruleGPL022 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 22, "条文"⟩,
      "供应商参加政府采购活动应当具备下列条件：（一）具有独立承担民事责任的能力；（二）具有良好的商业信誉和健全的财务会计制度；（三）具有履行合同所必需的设备和专业技术能力；（四）有依法缴纳税收和社会保障资金的良好记录；（五）参加政府采购活动前三年内，在经营活动中没有重大违法记录；（六）法律、行政法规规定的其他条件。采购人可以根据采购项目的特殊要求，规定供应商的特定条件，但不得以不合理的条件对供应商实行差别待遇或者歧视待遇。"⟩
    methods := [.literal, .systematic]
    conclusion := "六项一般条件及特定条件不得差别或歧视待遇"
    scopeNote := "仅剩判断：民事责任能力、商业信誉、财务会计制度是否健全、设备与专业技术能力、纳税和社保记录是否良好（事实认定）、特定条件是否出于项目特殊要求及是否“不合理”；“参加前三年”起算点原文未定：GPL-022(五)/GPR-017(四)指向投标截止日，GPR-021第3句与GPR-072第2款（评审阶段资格变化须通知、未通知中标无效）指向评审阶段；qualifiedFor 默认两个起算点结论一致才判、不一致交人工核（律师清单第12条，reading := .pick .submission / .pick .review 固定一种）；财库〔2022〕3号施行日前按处罚领域较大数额标准（外部输入），未提供则结论不定"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 19, "条文"⟩,
      "政府采购法第二十二条第一款第五项所称重大违法记录，是指供应商因违法经营受到刑事处罚或者责令停产停业、吊销许可证或者执照、较大数额罚款等行政处罚。供应商在参加政府采购活动前3年内因违法经营被禁止在一定期限内参加政府采购活动，期限届满的，可以参加政府采购活动。"⟩, .companionNorm, "重大违法记录类型、较大数额罚款200万元门槛、三年窗口与禁入期满"⟩] }
  (
    @RuleGauge.Route.largeFine,
    @RuleGauge.Route.Supplier.basic,
    @RuleGauge.Route.admitted)

@[legal_model] def ruleGPR019 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 19, "条文"⟩,
      "政府采购法第二十二条第一款第五项所称重大违法记录，是指供应商因违法经营受到刑事处罚或者责令停产停业、吊销许可证或者执照、较大数额罚款等行政处罚。供应商在参加政府采购活动前3年内因违法经营被禁止在一定期限内参加政府采购活动，期限届满的，可以参加政府采购活动。"⟩
    methods := [.literal, .systematic]
    conclusion := "重大违法记录类型、较大数额罚款200万元门槛、三年窗口与禁入期满"
    scopeNote := "仅剩判断：是否“因违法经营”受罚（事实认定）、“等行政处罚”下列举外处罚是否属重大违法记录；“参加前”起算点、第2款“期限届满的可以参加”两读、起算日为2月29日时的下界属解释（均已以定理列出，qualifiedAt取只解除禁入读法）；施行日前按处罚领域较大数额标准（外部输入），未提供则不定" }
  @RuleGauge.Route.Penalty.major

@[legal_model] def ruleGPR017 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 17, "条文"⟩,
      "参加政府采购活动的供应商应当具备政府采购法第二十二条第一款规定的条件，提供下列材料：（一）法人或者其他组织的营业执照等证明文件，自然人的身份证明；（二）财务状况报告，依法缴纳税收和社会保障资金的相关材料；（三）具备履行合同所必需的设备和专业技术能力的证明材料；（四）参加政府采购活动前3年内在经营活动中没有重大违法记录的书面声明；（五）具备法律、行政法规规定的其他条件的证明材料。采购项目有特殊要求的，供应商还应当提供其符合特殊要求的证明材料或者情况说明。"⟩
    methods := [.literal, .systematic]
    conclusion := "五类证明材料与特殊要求证明，声明不替代实质条件，实质条件按起算日切换罚款口径"
    scopeNote := "仅剩判断：材料是否真实（事实认定）、特殊要求的证明材料或情况说明是否充分；联合体成员是否各自提交材料条文未明示（解释）" }
  @RuleGauge.Route.Evidence.present

@[legal_model] def ruleGPR020 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 20, "条文"⟩,
      "采购人或者采购代理机构有下列情形之一的，属于以不合理的条件对供应商实行差别待遇或者歧视待遇：（一）就同一采购项目向供应商提供有差别的项目信息；（二）设定的资格、技术、商务条件与采购项目的具体特点和实际需要不相适应或者与合同履行无关；（三）采购需求中的技术、服务等要求指向特定供应商、特定产品；（四）以特定行政区域或者特定行业的业绩、奖项作为加分条件或者中标、成交条件；（五）对供应商采取不同的资格审查或者评审标准；（六）限定或者指定特定的专利、商标、品牌或者供应商；（七）非法限定供应商的所有制形式、组织形式或者所在地；（八）以其他不合理条件限制或者排斥潜在供应商。"⟩
    methods := [.literal, .systematic]
    conclusion := "八种差别歧视情形三值清单"
    scopeNote := "仅剩判断：第2项是否与项目具体特点和实际需要相适应或与合同履行有关、第3项技术服务等要求是否指向特定供应商或产品、第7项限定是否“非法”、第8项其他不合理条件；条款标注来自文件抽取" }
  @RuleGauge.Route.Restriction.discriminates

@[legal_model] def ruleGPR021 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 21, "条文"⟩,
      "采购人或者采购代理机构对供应商进行资格预审的，资格预审公告应当在省级以上人民政府财政部门指定的媒体上发布。已进行资格预审的，评审阶段可以不再对供应商资格进行审查。资格预审合格的供应商在评审阶段资格发生变化的，应当通知采购人和采购代理机构。资格预审公告应当包括采购人和采购项目名称、采购需求、对供应商的资格要求以及供应商提交资格预审申请文件的时间和地点。提交资格预审申请文件的时间自公告发布之日起不得少于5个工作日。"⟩
    methods := [.literal, .systematic]
    conclusion := "预审公告媒体内容与5个工作日、预审后可免审及资格变化通知（采购人自行预审没有代理机构时通知采购人即可）"
    scopeNote := "与MOF87-044开标后应当审查的字面冲突待解释；媒体是否为指定媒体外验" }
  (
    @RuleGauge.Route.preNotice,
    @RuleGauge.Route.recheck)

@[legal_model] def ruleGPR018 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 18, "条文"⟩,
      "单位负责人为同一人或者存在直接控股、管理关系的不同供应商，不得参加同一合同项下的政府采购活动。除单一来源采购项目外，为采购项目提供整体设计、规范编制或者项目管理、监理、检测等服务的供应商，不得再参加该采购项目的其他采购活动。"⟩
    methods := [.literal, .systematic]
    conclusion := "同一合同不同供应商关联限制与前期服务者排除"
    scopeNote := "仅剩判断：单位负责人是否同一人、是否有直接控股或管理关系、是否提供过整体设计等前期服务（事实认定）；联合体成员与他人关联采成员读法属解释；设计单位的关联方不在第2款射程" }
  (
    @RuleGauge.Route.related,
    @RuleGauge.Route.Supplier.independent)

@[legal_model] def ruleGPL024 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 24, "条文"⟩,
      "两个以上的自然人、法人或者其他组织可以组成一个联合体，以一个供应商的身份共同参加政府采购。以联合体形式进行政府采购的，参加联合体的供应商均应当具备本法第二十二条规定的条件，并应当向采购人提交联合协议，载明联合体各方承担的工作和义务。联合体各方应当共同与采购人签订采购合同，就采购合同约定的事项对采购人承担连带责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "两方以上、各方具备一般条件、联合协议载明分工、共同签约连带责任、按一个供应商计数"
    scopeNote := "无；成员条件与协议真实性外验，任一成员资格结论不定（如施行日前罚款未给领域标准）时联合体结论不定"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 22, "条文"⟩,
      "联合体中有同类资质的供应商按照联合体分工承担相同工作的，应当按照资质等级较低的供应商确定资质等级。以联合体形式参加政府采购活动的，联合体各方不得再单独参加或者与其他供应商另外组成联合体参加同一合同项下的政府采购活动。"⟩, .companionNorm, "同类资质同一分工取低与成员不得重复参加同一合同"⟩] }
  (
    @RuleGauge.Route.teamOK,
    @RuleGauge.Route.grade,
    @RuleGauge.Route.teamContract)

end RuleGauge.Sources.Route.Eligibility
