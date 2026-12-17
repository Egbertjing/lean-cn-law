-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Contest.Remedy
namespace RuleGauge.Contest

/-- Money for fixed amounts in yuan. Proportional fines use the same
unit as the purchase value and never floor a fractional lower bound. -/
@[legal_model] structure Band where
  lower : Nat
  upper : Nat
  deriving Repr, DecidableEq

@[legal_model] def Band.permits (b : Band) (n : Nat) : Bool := decide (b.lower ≤ n ∧ n ≤ b.upper)

@[legal_model] def exclusionYears : Band := ⟨1,3⟩

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Coordination where
  | access (rivalInformation revision : Bool)
  | instructed (substitutionOrChange : Bool)
  | agreedMaterialTerms
  | organization (direction jointAction : Bool)
  | designatedWinner
  | agreedAbandonment
  | other (coordinated targetOrExclusion : Bool)
  deriving Repr, DecidableEq

@[legal_model] def collusion : Coordination → Bool
  | .access access changed => access && changed
  | .instructed changed => changed
  | .agreedMaterialTerms | .designatedWinner | .agreedAbandonment => true
  | .organization direction joint => direction && joint
  | .other action goal => action && goal

theorem information_alone : collusion (.access true false) = false := rfl

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive SupplierAct where
  | falseBid (soughtAward : Bool)
  | exclusionByImproperMeans | concerted (conduct : Coordination)
  | bribeBuyerOrAgent | negotiationDuringTender
  | obstructInspection | falseInspectionStatement
  | bribePanel | refuseContract (justified : Bool)
  | inconsistentContract | transferContract | counterfeit | unilateralChange
  deriving Repr, DecidableEq

@[legal_model] def attractsBand : SupplierAct → Bool
  | .falseBid sought => sought
  | .concerted c => collusion c
  | .refuseContract justified => !justified
  | _ => true

/-- Only direct invalidity under Law 77(2) and Regulation 72(2).
Absence of this ground does not establish an award's validity. -/
@[legal_model] def directInvalid : SupplierAct → Bool
  | .falseBid sought => sought
  | .concerted c => collusion c
  | .exclusionByImproperMeans | .bribeBuyerOrAgent | .negotiationDuringTender
  | .bribePanel => true
  | _ => false

@[legal_model] structure QualificationChange where
  prequalified : Bool := false
  changedDuringReview : Bool := false
  toldBuyer : Bool := false
  toldAgent : Bool := false
  /-- False when the purchaser organises the procurement itself (no agency to notify). -/
  hasAgency : Bool := true
  deriving Repr

@[legal_model] def failedNotice (q : QualificationChange) : Bool :=
  q.prequalified && q.changedDuringReview && !(q.toldBuyer && (!q.hasAgency || q.toldAgent))

/-- GPR-072 para. 3 without an agency: telling the purchaser is enough. -/
theorem selfOrganised_buyerSuffices (q : QualificationChange)
    (h1 : q.hasAgency = false) (h2 : q.toldBuyer = true) : failedNotice q = false := by
  simp [failedNotice, h1, h2]

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Rate where
  | noFineHere | five | fiveToTen | competing
  deriving Repr, DecidableEq

@[legal_model] def permittedFine (r : Rate) (amount fine : Nat) : Option Bool :=
  if amount = 0 then none else
  match r with
  | .five => some (decide (1000*fine = 5*amount))
  | .fiveToTen => some (decide (5*amount ≤ 1000*fine ∧ 1000*fine ≤ 10*amount))
  | _ => none

theorem fixed_in_band (value fine : Nat) (h : permittedFine .five value fine = some true) :
    permittedFine .fiveToTen value fine = some true := by
  by_cases z : value = 0
  · simp [permittedFine,z] at h
  simp [permittedFine,z] at h ⊢
  omega

@[legal_model] structure SupplierEffect where
  fine : Rate
  listed : Bool
  exclusion : Option Band
  invalid : Bool
  confiscate : Bool
  licenceReview : Bool
  criminalReferral : Bool
  deriving Repr, DecidableEq

@[legal_model] def supplier (acts : List SupplierAct) (q : QualificationChange)
    (gain : Nat) (serious crime : Bool) : SupplierEffect :=
  let ordinary := acts.any attractsBand
  let missing := failedNotice q
  let r := if ordinary then (if missing then Rate.competing else .fiveToTen)
    else (if missing then Rate.five else .noFineHere)
  ⟨r,ordinary || missing,if ordinary then some exclusionYears else none,
    acts.any directInvalid || missing, ordinary && gain > 0,ordinary && serious,ordinary && crime⟩

theorem invalidity_iff (as : List SupplierAct) (q : QualificationChange)
    (g : Nat) (s k : Bool) :
    (supplier as q g s k).invalid = true ↔
    (∃ x ∈ as, directInvalid x = true) ∨ failedNotice q = true := by
  simp [supplier,List.any_eq_true]

theorem invalid_listed (as : List SupplierAct) (q : QualificationChange)
    (g : Nat) (s k : Bool) (h : (supplier as q g s k).invalid = true) :
    (supplier as q g s k).listed = true := by
  simp only [supplier,Bool.or_eq_true,List.any_eq_true] at h ⊢
  rcases h with ⟨a,mem,v⟩ | notice
  · left
    exact ⟨a,mem,by cases a <;> simp_all [directInvalid,attractsBand]⟩
  · exact .inr notice

theorem no_notice_specific (q : QualificationChange) (h : failedNotice q = true)
    (g : Nat) (s k : Bool) :
    supplier [] q g s k = ⟨.five,true,none,true,false,false,false⟩ := by
  simp [supplier,h]

theorem inspection_counterexample :
    (supplier [.obstructInspection] {} 0 false false).listed = true ∧
    (supplier [.obstructInspection] {} 0 false false).invalid = false := by decide +kernel

/-- Discretionary maximum only, not a prescribed amount. -/
@[legal_model] def agencyCap (gain : Nat) := if gain = 0 then 10000 else min (3*gain) 30000

theorem agency_bounded (gain : Nat) : agencyCap gain ≤ 30000 ∧
    (0 < gain → agencyCap gain ≤ 3*gain) := by
  unfold agencyCap
  split <;> omega

theorem agency_saturation (gain : Nat) :
    agencyCap gain = 30000 ↔ 10000 ≤ gain := by
  unfold agencyCap
  split <;> omega

theorem agency_discontinuity : agencyCap 0 > agencyCap 1 := by decide +kernel

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Participant where
  | buyer | agency | staff
  deriving DecidableEq, Repr

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Breach where
  | unauthorizedMethod | raisedStandard | discrimination | negotiation
  | noContractAfterNotice | refusedInspection
  | colluded (facts : Coordination) | receivedBenefit | falseInspection | leakedReserve
  | hiddenFiles | destroyedFiles | fabricatedFiles | alteredFiles
  deriving Repr

@[legal_auxiliary "程序的中间状态或计算结果标签，实际条件见返回该类型的判断函数。"]
inductive Track where
  | outside | ordinary | integrity | records
  deriving Repr, DecidableEq

@[legal_model] def track (who : Participant) (act : Breach) : Track :=
  match act with
  | .colluded c => if collusion c then .integrity else .outside
  | .receivedBenefit | .falseInspection | .leakedReserve => .integrity
  | .hiddenFiles | .destroyedFiles | .fabricatedFiles | .alteredFiles =>
    if who = .staff then .outside else .records
  | _ => if who = .staff then .outside else .ordinary

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Fine where
  | none | optionalCap (yuan : Nat) | range (yuan : Band) | consultOtherRules
  deriving DecidableEq, Repr

@[legal_model] def participantFine (who : Participant) (act : Breach) (crime : Bool) : Fine :=
  match track who act with
  | .outside => .none
  | .ordinary => .optionalCap 100000
  | .integrity => if crime then .none else .range ⟨50000,250000⟩
  | .records => .range ⟨20000,100000⟩

theorem integrity_split (who : Participant) (a : Breach) (h : track who a = .integrity) :
    participantFine who a true = .none ∧
    participantFine who a false = .range ⟨50000,250000⟩ := by
  simp [participantFine,h]

/-- Article 78 of the Law grants discretion, unlike the supplier bar. -/
@[legal_model] def optionalAgencyBar (who : Participant) (agencyBusinessViolation : Bool) : Option Band :=
  if who = .agency ∧ agencyBusinessViolation then some exclusionYears else none

@[legal_model] def civil (violation damage cause : Bool) : Bool := violation && damage && cause

theorem civil_gate (v d c : Bool) : civil v d c = true ↔
    v = true ∧ d = true ∧ c = true := by simp [civil,and_assoc]

@[legal_model] structure ExpertFacts where
  departedFromIndependentReview : Bool := false
  disclosure : Bool := false
  influencedResult : Bool := false
  conflict : Bool := false
  recused : Bool := false
  tookBenefit : Bool := false
  criminalBenefit : Bool := false
  deriving Repr

@[legal_model] structure ExpertEffect where
  invalidOpinion : Bool
  mayCollectFee : Bool
  lowerBand : Bool
  upperBand : Bool
  prohibitReview : Bool
  criminal : Bool
  deriving Repr, DecidableEq

/-- Potential overlapping grounds are preserved. Never add two fines for
the same conduct. The lower and upper statutory bands are defined below. -/
@[legal_model] def expert (x : ExpertFacts) : ExpertEffect :=
  let departure := x.departedFromIndependentReview || x.disclosure
  let conflict := x.conflict && !x.recused
  let improper := departure || conflict || x.tookBenefit
  let upper := (departure && x.influencedResult) || conflict ||
    (x.tookBenefit && !x.criminalBenefit)
  ⟨improper,!improper,departure && !x.influencedResult,upper,upper,
    x.tookBenefit && x.criminalBenefit⟩

@[legal_model] def expertBand (upper : Bool) : Band := if upper then ⟨20000,50000⟩ else ⟨2000,20000⟩

theorem no_fee_for_invalid (x : ExpertFacts) :
    (expert x).invalidOpinion = true ↔ (expert x).mayCollectFee = false := by
  have inv (b : Bool) : b = true ↔ (!b) = false := by cases b <;> decide
  exact inv _

theorem conflict_prohibits (x : ExpertFacts) (h : x.conflict = true)
    (nr : x.recused = false) : (expert x).prohibitReview = true := by
  simp [expert,h,nr]

@[legal_model] structure History where
  caseId : Nat
  day : Nat
  unsubstantiated : Bool
  deriving Repr

/-- The operator supplies the legally applicable 12-month boundary. Avoid
treating a resubmission with the same case id as another complaint. -/
@[legal_model] def unsupportedCount (start today : Nat) (records : List History) : Nat :=
  ((records.filter fun r => r.unsubstantiated && start ≤ r.day && r.day ≤ today).map
    History.caseId).eraseDups.length

@[legal_model] def complaintDiscipline (start today : Nat) (records : List History) (m : Misconduct) :
    Bool × Option Band :=
  (decide (3 ≤ unsupportedCount start today records) || malicious m,
   if malicious m then some exclusionYears else none)

theorem complaint_bar_iff (start today : Nat) (records : List History) (m : Misconduct) :
    (complaintDiscipline start today records m).2 = some exclusionYears ↔ malicious m = true := by
  simp [complaintDiscipline]

theorem repeated_but_not_malicious :
    complaintDiscipline 0 50 [⟨1,1,true⟩,⟨2,2,true⟩,⟨3,3,true⟩] {} = (true,none) := by
  decide +kernel

end RuleGauge.Contest

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Contest.Liability

@[legal_model] def ruleGPL077 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 77, "条文"⟩,
      "供应商有下列情形之一的，处以采购金额千分之五以上千分之十以下的罚款，列入不良行为记录名单，在一至三年内禁止参加政府采购活动，有违法所得的，并处没收违法所得，情节严重的，由工商行政管理机关吊销营业执照；构成犯罪的，依法追究刑事责任：（一）提供虚假材料谋取中标、成交的；（二）采取不正当手段诋毁、排挤其他供应商的；（三）与采购人、其他供应商或者采购代理机构恶意串通的；（四）向采购人、采购代理机构行贿或者提供其他不正当利益的；（五）在招标采购过程中与采购人进行协商谈判的；（六）拒绝有关部门监督检查或者提供虚假情况的。供应商有前款第（一）至（五）项情形之一的，中标、成交无效。"⟩
    methods := [.literal, .systematic]
    conclusion := "六项罚款列名禁入、前五项中标成交无效、第（三）项恶意串通按GPR-074认定后接入"
    scopeNote := "罚款在5‰至10‰内的具体数额、情节严重、违法所得、构成犯罪为外部输入；视为串通（MOF87-037）不经另行认定不进入本条"
    supporting := [
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 78, "条文"⟩,
      "采购代理机构在代理政府采购业务中有违法行为的，按照有关法律规定处以罚款，可以在一至三年内禁止其代理政府采购业务，构成犯罪的，依法追究刑事责任。"⟩, .relatedProvision, "代理机构1至3年禁业为可选(对比第77条供应商必禁)；限代理业务中的违法"⟩,
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 66, "条文"⟩,
      "政府采购法第七十一条规定的罚款，数额为10万元以下。政府采购法第七十二条规定的罚款，数额为5万元以上25万元以下。"⟩, .companionNorm, "法71可并处上限与法72非刑事区间"⟩,
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 72, "条文"⟩,
      "供应商有下列情形之一的，依照政府采购法第七十七条第一款的规定追究法律责任：（一）向评标委员会、竞争性谈判小组或者询价小组成员行贿或者提供其他不正当利益；（二）中标或者成交后无正当理由拒不与采购人签订政府采购合同；（三）未按照采购文件确定的事项签订政府采购合同；（四）将政府采购合同转包；（五）提供假冒伪劣产品；（六）擅自变更、中止或者终止政府采购合同。供应商有前款第一项规定情形的，中标、成交无效。评审阶段资格发生变化，供应商未依照本条例第二十一条的规定通知采购人和采购代理机构的，处以采购金额5‰的罚款，列入不良行为记录名单，中标、成交无效。"⟩, .companionNorm, "六项准用与预审资格变化漏告独立后果"⟩] }
  (
    @RuleGauge.Contest.Band.permits,
    @RuleGauge.Contest.attractsBand,
    @RuleGauge.Contest.directInvalid,
    @RuleGauge.Contest.permittedFine,
    @RuleGauge.Contest.supplier,
    @RuleGauge.Contest.agencyCap)

@[legal_model] def ruleGPR073 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 73, "条文"⟩,
      "供应商捏造事实、提供虚假材料或者以非法手段取得证明材料进行投诉的，由财政部门列入不良行为记录名单，禁止其1至3年内参加政府采购活动。"⟩
    methods := [.literal, .systematic]
    conclusion := "虚假恶意投诉列名及禁入"
    scopeNote := "仅剩判断：是否捏造事实、提供虚假材料或以非法手段取得证明材料，1至3年取哪一年限（裁量）；94号令第37条来源存疑推定超出本条（presumption_only_order94）"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 37, "条文"⟩,
      "投诉人在全国范围12个月内三次以上投诉查无实据的，由财政部门列入不良行为记录名单。投诉人有下列行为之一的，属于虚假、恶意投诉，由财政部门列入不良行为记录名单，禁止其1至3年内参加政府采购活动：（一）捏造事实;（二）提供虚假材料;（三）以非法手段取得证明材料。证据来源的合法性存在明显疑问，投诉人无法证明其取得方式合法的，视为以非法手段取得证明材料。"⟩, .companionNorm, "全国十二个月去重计数和恶意禁入"⟩] }
  (
    @RuleGauge.Contest.exclusionYears,
    @RuleGauge.Contest.complaintDiscipline)

@[legal_model] def ruleGPR074 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 74, "条文"⟩,
      "有下列情形之一的，属于恶意串通，对供应商依照政府采购法第七十七条第一款的规定追究法律责任，对采购人、采购代理机构及其工作人员依照政府采购法第七十二条的规定追究法律责任：（一）供应商直接或者间接从采购人或者采购代理机构处获得其他供应商的相关情况并修改其投标文件或者响应文件；（二）供应商按照采购人或者采购代理机构的授意撤换、修改投标文件或者响应文件；（三）供应商之间协商报价、技术方案等投标文件或者响应文件的实质性内容；（四）属于同一集团、协会、商会等组织成员的供应商按照该组织要求协同参加政府采购活动；（五）供应商之间事先约定由某一特定供应商中标、成交；（六）供应商之间商定部分供应商放弃参加政府采购活动或者放弃中标、成交；（七）供应商与采购人或者采购代理机构之间、供应商相互之间，为谋求特定供应商中标、成交或者排斥其他供应商的其他串通行为。"⟩
    methods := [.literal, .systematic]
    conclusion := "七项恶意串通的要件、供应商依GPL-077与采购人一方依GPL-072分流、与第37条视为串通的范围对照"
    scopeNote := "各项要件（获得并修改、授意、协商、按组织要求、事先约定、商定、谋求目的）的证据认定为外部输入；第（一）项“间接”获得时采购人一方是否须知情未另设要件" }
  @RuleGauge.Contest.collusion

@[legal_model] def ruleGPR072 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 72, "条文"⟩,
      "供应商有下列情形之一的，依照政府采购法第七十七条第一款的规定追究法律责任：（一）向评标委员会、竞争性谈判小组或者询价小组成员行贿或者提供其他不正当利益；（二）中标或者成交后无正当理由拒不与采购人签订政府采购合同；（三）未按照采购文件确定的事项签订政府采购合同；（四）将政府采购合同转包；（五）提供假冒伪劣产品；（六）擅自变更、中止或者终止政府采购合同。供应商有前款第一项规定情形的，中标、成交无效。评审阶段资格发生变化，供应商未依照本条例第二十一条的规定通知采购人和采购代理机构的，处以采购金额5‰的罚款，列入不良行为记录名单，中标、成交无效。"⟩
    methods := [.literal, .systematic]
    conclusion := "六项准用与预审资格变化漏告独立后果"
    scopeNote := "仅剩判断：拒签是否有“正当理由”、是否假冒伪劣、变更中止终止是否“擅自”、同一事实触及多项时的处罚竞合（Rate.competing 交人工）；无代理机构时只需通知采购人" }
  @RuleGauge.Contest.failedNotice

@[legal_model] def ruleGPL071 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 71, "条文"⟩,
      "采购人、采购代理机构有下列情形之一的，责令限期改正，给予警告，可以并处罚款，对直接负责的主管人员和其他直接责任人员，由其行政主管部门或者有关机关给予处分，并予通报：（一）应当采用公开招标方式而擅自采用其他方式采购的；（二）擅自提高采购标准的；（三）以不合理的条件对供应商实行差别待遇或者歧视待遇的；（四）在招标采购过程中与投标人进行协商谈判的；（五）中标、成交通知书发出后不与中标、成交供应商签订采购合同的；（六）拒绝有关部门依法实施监督检查的。"⟩
    methods := [.literal, .systematic]
    conclusion := "六项情形→限期改正、警告(无情节门槛)、可并处10万元以下罚款(实施条例第66条)、两类责任人员处分、通报"
    scopeNote := "仅剩判断：六项事实、条件是否“不合理”、提高标准是否“擅自”、未签合同由哪一方拒签、哪些日子是法定休假日（外部日历）；处分由行政主管部门决定；影响结果的处理见第73条(Remedy)；第（五）项30日按民法典第201、203、204条（ https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250312_1958939.html ）末日逢法定休假日顺延（unsigned71Rolled）；已有 Deepen/ContestLaw unsigned71 未顺延，见 unsigned71_holiday_fix"
    supporting := [
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 72, "条文"⟩,
      "采购人、采购代理机构及其工作人员有下列情形之一，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，处以罚款，有违法所得的，并处没收违法所得，属于国家机关工作人员的，依法给予行政处分：（一）与供应商或者采购代理机构恶意串通的；（二）在采购过程中接受贿赂或者获取其他不正当利益的；（三）在有关部门依法实施的监督检查中提供虚假情况的；（四）开标前泄露标底的。"⟩, .relatedProvision, "四类行为：构成犯罪→刑责；否则罚款5万至25万、有所得没收、国家机关工作人员处分"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 76, "条文"⟩,
      "采购人、采购代理机构违反本法规定隐匿、销毁应当保存的采购文件或者伪造、变造采购文件的，由政府采购监督管理部门处以二万元以上十万元以下的罚款，对其直接负责的主管人员和其他直接责任人员依法给予处分；构成犯罪的，依法追究刑事责任。"⟩, .relatedProvision, "隐匿销毁限于15年保存期内(第42条)，伪造变造不限期；2万至10万元罚款不因犯罪而免"⟩,
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 74, "条文"⟩,
      "有下列情形之一的，属于恶意串通，对供应商依照政府采购法第七十七条第一款的规定追究法律责任，对采购人、采购代理机构及其工作人员依照政府采购法第七十二条的规定追究法律责任：（一）供应商直接或者间接从采购人或者采购代理机构处获得其他供应商的相关情况并修改其投标文件或者响应文件；（二）供应商按照采购人或者采购代理机构的授意撤换、修改投标文件或者响应文件；（三）供应商之间协商报价、技术方案等投标文件或者响应文件的实质性内容；（四）属于同一集团、协会、商会等组织成员的供应商按照该组织要求协同参加政府采购活动；（五）供应商之间事先约定由某一特定供应商中标、成交；（六）供应商之间商定部分供应商放弃参加政府采购活动或者放弃中标、成交；（七）供应商与采购人或者采购代理机构之间、供应商相互之间，为谋求特定供应商中标、成交或者排斥其他供应商的其他串通行为。"⟩, .companionNorm, "七项恶意串通的要件、供应商依GPL-077与采购人一方依GPL-072分流、与第37条视为串通的范围对照"⟩,
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 66, "条文"⟩,
      "政府采购法第七十一条规定的罚款，数额为10万元以下。政府采购法第七十二条规定的罚款，数额为5万元以上25万元以下。"⟩, .companionNorm, "法71可并处上限与法72非刑事区间"⟩] }
  (
    @RuleGauge.Contest.track,
    @RuleGauge.Contest.participantFine)

@[legal_model] def ruleCK2023 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2" "政府采购代理机构管理暂行办法", "2018-03-01", 23, "条文"⟩,
      "代理机构及其工作人员违反政府采购法律法规的行为，依照政府采购法律法规进行处理；涉嫌犯罪的，依法移送司法机关处理。代理机构的违法行为给他人造成损失的，依法承担民事责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "民事责任与禁业裁量分开"
    scopeNote := "仅剩判断：违法行为事实、是否\"涉嫌犯罪\"、损失及因果关系"
    supporting := [
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 78, "条文"⟩,
      "采购代理机构在代理政府采购业务中有违法行为的，按照有关法律规定处以罚款，可以在一至三年内禁止其代理政府采购业务，构成犯罪的，依法追究刑事责任。"⟩, .companionNorm, "代理机构1至3年禁业为可选(对比第77条供应商必禁)；限代理业务中的违法"⟩,
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 79, "条文"⟩,
      "政府采购当事人有本法第七十一条、第七十二条、第七十七条违法行为之一，给他人造成损失的，并应依照有关民事法律规定承担民事责任。"⟩, .companionNorm, "限第71、72、77条违法致损"⟩,
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 76, "条文"⟩,
      "政府采购当事人违反政府采购法和本条例规定，给他人造成损失的，依法承担民事责任。"⟩, .companionNorm, "违法致损"⟩,
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 80, "条文"⟩,
      "政府采购当事人违反本办法规定，给他人造成损失的，依法承担民事责任。"⟩, .companionNorm, "违反本办法任何规定致损"⟩] }
  (
    @RuleGauge.Contest.optionalAgencyBar,
    @RuleGauge.Contest.civil)

@[legal_model] def ruleGPR075 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 75, "条文"⟩,
      "政府采购评审专家未按照采购文件规定的评审程序、评审方法和评审标准进行独立评审或者泄露评审文件、评审情况的，由财政部门给予警告，并处2000元以上2万元以下的罚款；影响中标、成交结果的，处2万元以上5万元以下的罚款，禁止其参加政府采购评审活动。政府采购评审专家与供应商存在利害关系未回避的，处2万元以上5万元以下的罚款，禁止其参加政府采购评审活动。政府采购评审专家收受采购人、采购代理机构、供应商贿赂或者获取其他不正当利益，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，处2万元以上5万元以下的罚款，禁止其参加政府采购评审活动。政府采购评审专家有上述违法行为的，其评审意见无效，不得获取评审费；有违法所得的，没收违法所得；给他人造成损失的，依法承担民事责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "评审偏离泄密回避利益分流"
    scopeNote := "仅剩判断：是否偏离独立评审或泄露、是否存在利害关系、是否收受贿赂或不正当利益及是否构成犯罪、是否影响结果、违法所得与损失；警告只挂第一句（解释选择）" }
  (
    @RuleGauge.Contest.expert,
    @RuleGauge.Contest.expertBand)

@[legal_model] def ruleMOF94037 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 37, "条文"⟩,
      "投诉人在全国范围12个月内三次以上投诉查无实据的，由财政部门列入不良行为记录名单。投诉人有下列行为之一的，属于虚假、恶意投诉，由财政部门列入不良行为记录名单，禁止其1至3年内参加政府采购活动：（一）捏造事实;（二）提供虚假材料;（三）以非法手段取得证明材料。证据来源的合法性存在明显疑问，投诉人无法证明其取得方式合法的，视为以非法手段取得证明材料。"⟩
    methods := [.literal, .systematic]
    conclusion := "全国十二个月去重计数和恶意禁入"
    scopeNote := "仅剩判断：每次投诉是否“查无实据”、是否捏造事实或提供虚假材料或非法取得、禁入年限取值；“12个月”回溯窗口首日是否计入原文未定，两种口径并列（windowStart）" }
  @RuleGauge.Contest.unsupportedCount

end RuleGauge.Sources.Contest.Liability
