-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Policy
import CnLaw.Semantics.Economic.GovernmentProcurement.Route.Methods
import CnLaw.Semantics.Economic.GovernmentProcurement.Contest.Oversight

/-!
Formalisation of the policy-preference rows of `data/government_procurement/coverage.csv`
that were checklists (partial, no theorem) or not modelled (open). Official texts,
read 2026-12-13:

* 财库〔2020〕46号《政府采购促进中小企业发展管理办法》, attachment PDF
  https://www.mof.gov.cn/gkml/caizhengwengao/wg2021/wg202101/202106/P020210604558958027276.pdf
* 财库〔2022〕19号 https://www.ccgp.gov.cn/zcfg/mof/202205/t20220531_17999872.htm
* 财库〔2014〕68号 https://www.ccgp.gov.cn/zcfg/mof/201406/t20140616_4619272.htm
* 财库〔2017〕141号 https://www.ccgp.gov.cn/zcfg/mof/201709/t20170904_8787205.htm
* 财库〔2019〕9号 https://www.ccgp.gov.cn/zcfg/mof/201902/t20190213_11628855.htm
* 国办发〔2025〕34号 https://www.mof.gov.cn/zhengwuxinxi/caizhengxinwen/202509/t20250930_3973725.htm
  (第一部分(二) formula is an image on that page, W020250930653315134161.jpg:
  "产品在中国境内生产的组件成本 / 产品总成本 ≥ 规定比例")
* Core texts: GPL 71/77, GPR 23/66/68, MOF87 17 (`data/government_procurement/articles.csv`).

Facts (classification, truth of documents, "合理", "原则上" departures) stay
Boolean inputs. Dates are yyyymmdd keys.
-/
namespace RuleGauge.Formal.Policy

open RuleGauge.Fulfil (Sector Size)

/-! ## 46号第5条: size and financial indicators -/

/-- 46号第5条 lists six scale indicators ("注册资本、资产总额、营业收入、从业人员、
    利润、纳税额等"). The list ends in "等": other indicators are `SizeClause.unlisted`. -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive ScaleIndicator where
  | registeredCapital | totalAssets | revenue | headcount | profit | taxPaid
  deriving DecidableEq, Repr

/-- Where the solicitation uses the indicator. 第5条 bars two uses only:
    "供应商的资格要求或者评审因素". `otherUse` is any other use, e.g. the data
    the 46号附1 声明函 itself asks for. -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive IndicatorUse where | qualification | scoring | otherUse
  deriving DecidableEq, Repr

/-- One clause of a solicitation under 第5条.
    `listed k u t`: a listed indicator with threshold `t`;
    `unlisted u`: another indicator, whether it is a "规模条件和财务指标" under
    "等" is an external finding;
    `treatment differential`: a clause on 股权结构、经营年限 "等方面"; whether it is
    差别待遇或者歧视待遇 against SMEs is an external finding. -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive SizeClause where
  | listed (k : ScaleIndicator) (u : IndicatorUse) (threshold : Nat)
  | unlisted (u : IndicatorUse)
  | treatment (ownership : Bool) (differential : Bool)
  deriving DecidableEq, Repr

/-- 46号第5条 verdict on one clause: `some false` barred, `some true` not caught,
    `none` needs the external finding ("等"). -/
@[legal_model] def sizeClauseVerdict : SizeClause → Option Bool
  | .listed _ u _ => some (u == .otherUse)
  | .unlisted u => if u == .otherUse then some true else none
  | .treatment _ d => some (!d)

/-- A solicitation is barred if any clause is barred, clear if every clause is
    clear, otherwise undetermined. -/
@[legal_model] def sizeClausesOK (cs : List SizeClause) : Option Bool :=
  if cs.any (fun c => sizeClauseVerdict c == some false) then some false
  else if cs.all (fun c => sizeClauseVerdict c == some true) then some true
  else none

/-- Every listed indicator, used as a qualification or as a scoring factor, is
    barred whatever the threshold (even a threshold of zero). -/
theorem listed_barred (k : ScaleIndicator) (u : IndicatorUse) (hu : u ≠ .otherUse)
    (t : Nat) : sizeClauseVerdict (.listed k u t) = some false := by
  cases u <;> simp_all [sizeClauseVerdict]

/-- The data the 46号附1 declaration asks for (从业人员、营业收入、资产总额) are
    listed indicators, but not used as qualification or scoring: 第5条 does not
    reach them. -/
theorem declaration_data_free (t : Nat) :
    sizeClausesOK [.listed .headcount .otherUse t, .listed .revenue .otherUse t,
      .listed .totalAssets .otherUse t] = some true := by
  simp [sizeClausesOK, sizeClauseVerdict]

/-- One barred clause bars the whole solicitation. -/
theorem one_clause_bars (cs : List SizeClause) (c : SizeClause) (hc : c ∈ cs)
    (bad : sizeClauseVerdict c = some false) : sizeClausesOK cs = some false := by
  have : cs.any (fun c => sizeClauseVerdict c == some false) = true :=
    List.any_eq_true.mpr ⟨c, hc, by simp [bad]⟩
  simp [sizeClausesOK, this]

/-- Counter-check: "营业收入不低于5000万元" as a qualification is barred, the same
    figure as an unlisted-indicator scoring item is left to the external finding. -/
theorem revenue_gate_barred :
    sizeClausesOK [.listed .revenue .qualification 50000000] = some false ∧
    sizeClausesOK [.unlisted .scoring] = none ∧
    sizeClausesOK [.treatment false true] = some false := by decide

/-- Agreement with MOF87 第17条 (`Tender.biased`), which bars the same six indicators
    "作为资格要求或者评审因素": on listed indicators the two texts give the same
    answer. 46号 reaches all methods and works; 87号令 only goods/services tender. -/
theorem listed_agrees_mof87 (k : ScaleIndicator) (u : IndicatorUse) (t : Nat) :
    sizeClauseVerdict (.listed k u t) = some false ↔
      Tender.biased (u == .qualification) (u == .scoring) false false = true := by
  cases u <;> simp [sizeClauseVerdict, Tender.biased]

@[legal_model] def SizeClause.scaleQualification : SizeClause → Bool
  | .listed _ .qualification _ => true
  | _ => false

@[legal_model] def SizeClause.scaleScoring : SizeClause → Bool
  | .listed _ .scoring _ => true
  | _ => false

@[legal_model] def SizeClause.ownershipBias : SizeClause → Bool
  | .treatment true d => d
  | _ => false

@[legal_model] def SizeClause.yearsBias : SizeClause → Bool
  | .treatment false d => d
  | _ => false

/-- A clear verdict here implies the old checklist `Fulfil.neutralSME` passes on the
    flags read from the same clauses. -/
theorem clear_implies_neutral (cs : List SizeClause) (h : sizeClausesOK cs = some true) :
    Fulfil.neutralSME (cs.any SizeClause.scaleQualification) (cs.any SizeClause.scaleScoring)
      (cs.any SizeClause.ownershipBias) (cs.any SizeClause.yearsBias) = true := by
  have hall : ∀ c ∈ cs, sizeClauseVerdict c = some true := by
    unfold sizeClausesOK at h
    split at h
    · simp at h
    · split at h
      · rename_i _ h2
        intro c hc
        simpa using (List.all_eq_true.mp h2) c hc
      · simp at h
  have key : ∀ c ∈ cs, c.scaleQualification = false ∧ c.scaleScoring = false ∧
      c.ownershipBias = false ∧ c.yearsBias = false := by
    intro c hc
    have v := hall c hc
    cases c with
    | listed k u t => cases u <;> simp_all [sizeClauseVerdict, SizeClause.scaleQualification,
        SizeClause.scaleScoring, SizeClause.ownershipBias, SizeClause.yearsBias]
    | unlisted u => simp [SizeClause.scaleQualification, SizeClause.scaleScoring,
        SizeClause.ownershipBias, SizeClause.yearsBias]
    | treatment ow d => cases ow <;> cases d <;> simp_all [sizeClauseVerdict,
        SizeClause.scaleQualification, SizeClause.scaleScoring, SizeClause.ownershipBias,
        SizeClause.yearsBias]
  have e1 : cs.any SizeClause.scaleQualification = false :=
    List.any_eq_false.mpr fun c hc => by simp [(key c hc).1]
  have e2 : cs.any SizeClause.scaleScoring = false :=
    List.any_eq_false.mpr fun c hc => by simp [(key c hc).2.1]
  have e3 : cs.any SizeClause.ownershipBias = false :=
    List.any_eq_false.mpr fun c hc => by simp [(key c hc).2.2.1]
  have e4 : cs.any SizeClause.yearsBias = false :=
    List.any_eq_false.mpr fun c hc => by simp [(key c hc).2.2.2]
  simp [Fulfil.neutralSME, e1, e2, e3, e4]

/-! ## 46号第6条: cases where no reservation is needed -/

/-- 46号第6条第二款（一）至（五）. Each fact is external. -/
@[legal_model] structure ReserveFacts where
  nonEnterprise : Bool := false
  irreplaceable : Bool := false
  supplyRisk : Bool := false
  framework : Bool := false
  provincial : Bool := false
  deriving DecidableEq, Repr

@[legal_model] def ReserveFacts.excepted (f : ReserveFacts) : Bool :=
  Fulfil.reservationException f.nonEnterprise f.irreplaceable f.supplyRisk f.framework f.provincial

/-- 46号第6条第三款："除上述情形外，其他均为适宜由中小企业提供的情形". The five
    cases and "suitable" are complementary and exhaustive. -/
@[legal_model] def suitableForSME (f : ReserveFacts) : Bool := !f.excepted

theorem suitable_iff (f : ReserveFacts) :
    suitableForSME f = true ↔
      f.nonEnterprise = false ∧ f.irreplaceable = false ∧ f.supplyRisk = false ∧
      f.framework = false ∧ f.provincial = false := by
  simp [suitableForSME, ReserveFacts.excepted, Fulfil.reservationException, and_assoc]

/-- Any one case, above the purchase threshold, from 2021-01-01 and without a
    local override, takes the project out of reservation (第7、8条 "适宜由中小企业
    提供的"). -/
theorem excepted_exempt (f : ReserveFacts) (h : f.excepted = true) (s : Sector)
    (t b d : Nat) (hb : t ≤ b) (hd : 20210101 ≤ d) (tl : Bool) :
    Fulfil.classifyReserve s t b d f.excepted false tl = .exempt := by
  have h1 : ¬ d < 20210101 := by omega
  have h2 : ¬ b < t := by omega
  simp [Fulfil.classifyReserve, h, h1, h2]

/-- A suitable project above the threshold is never exempt: it is reserved
    (exclusive or aggregate) or, for the undocumented works period, sent to review. -/
theorem suitable_not_exempt (f : ReserveFacts) (h : suitableForSME f = true) (s : Sector)
    (t b d : Nat) (tl : Bool) :
    Fulfil.classifyReserve s t b d f.excepted false tl ≠ .exempt := by
  have he : f.excepted = false := by simpa [suitableForSME] using h
  simp only [Fulfil.classifyReserve, he, Bool.false_or, Bool.false_eq_true, ite_false]
  split
  · simp
  split
  · simp
  split
  · simp
  · cases s <;> simp only <;> (try split) <;> simp

/-- Counter-check: a framework-agreement project (第6条第二款（四）) at 150万元
    is exempt, the same project without that case is exclusive (第7条). -/
theorem framework_example :
    Fulfil.classifyReserve .goods 1000000 150000000 20250101
      ({ framework := true } : ReserveFacts).excepted false false = .exempt ∧
    Fulfil.classifyReserve .goods 1000000 150000000 20250101
      ({} : ReserveFacts).excepted false false = .exclusive := by decide

/-! ## 46号第13条, 141号第二条第二款, 34号第四部分(二): publishing proof papers -/

/-- The proof papers of the four policies. -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Paper where | smeDeclaration | welfareDeclaration | domesticDeclaration | prisonCertificate
  deriving DecidableEq, Repr

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive PubTime where | withResult | atCandidates | noRule
  deriving DecidableEq, Repr

/-- When a winner's paper must be made public.
    * 46号第13条第一款: with the award result; 第二款: for 招标投标法 works, at the
      publicity of the candidates (whether 第一款 also applies to those works is
      not said; the model applies 第二款 only).
    * 141号第二条第二款: welfare declaration "随中标、成交结果同时公告".
    * 34号第四部分(二)第二款: domestic declaration "随中标、成交结果同时公告".
    * 68号: no publication clause for the prison certificate. -/
@[legal_model] def pubTime (p : Paper) (tenderWorks : Bool) : PubTime :=
  match p with
  | .smeDeclaration => if tenderWorks then .atCandidates else .withResult
  | .welfareDeclaration | .domesticDeclaration => .withResult
  | .prisonCertificate => .noRule

/-- 46号第13条第一款 binds only winners who "享受本办法规定的中小企业扶持政策":
    read as winning a reserved lot or receiving a price channel. -/
@[legal_model] def enjoyedSupport (reservedLot : Bool) (ch : RuleGauge.Policy.Channel) : Bool :=
  reservedLot || ch != .none

/-- Publication check for the SME declaration: `resultDay`, `candidateDay` and
    `pubDay` are day indices (yyyymmdd). -/
@[legal_model] def smePublicationOK (tenderWorks reservedLot : Bool) (ch : RuleGauge.Policy.Channel)
    (resultDay candidateDay : Nat) (pubDay : Option Nat) : Bool :=
  if !enjoyedSupport reservedLot ch then true
  else match pubTime .smeDeclaration tenderWorks, pubDay with
    | .withResult, some d => d == resultDay
    | .atCandidates, some d => d == candidateDay
    | _, _ => false

/-- The three declaration texts that have a publication rule agree outside
    招标投标法 works; the prison certificate alone has none (gap in 68号). -/
theorem publication_texts_align :
    pubTime .smeDeclaration false = .withResult ∧
    pubTime .welfareDeclaration false = .withResult ∧
    pubTime .domesticDeclaration false = .withResult ∧
    ∀ w, pubTime .prisonCertificate w = .noRule := by
  refine ⟨rfl, rfl, rfl, fun _ => rfl⟩

/-- 招标投标法 works: the declaration is public at the candidate publicity, hence
    strictly before the result when the candidates are published first. Publishing
    only with the result (`pubDay = resultDay`) then fails. -/
theorem works_published_before_result (r c : Nat) (hc : c < r) (ch : RuleGauge.Policy.Channel)
    (hch : ch ≠ .none) :
    smePublicationOK true false ch r c (some c) = true ∧
    smePublicationOK true false ch r c (some r) = false := by
  have : (ch != .none) = true := by simpa using hch
  constructor
  · simp [smePublicationOK, enjoyedSupport, this, pubTime]
  · have hr : (r == c) = false := by simp; omega
    simp [smePublicationOK, enjoyedSupport, this, pubTime, hr]

/-- A medium firm winning a non-reserved lot gets no price channel (第9条 only
    benefits small/micro supply) and so has no publication duty; a small winner
    with the full channel must publish. -/
theorem publication_needs_support :
    smePublicationOK false false .none 20260301 0 none = true ∧
    smePublicationOK false false .full 20260301 0 none = false ∧
    smePublicationOK false true .none 20260301 0 (some 20260301) = true := by decide

/-- Agreement with the old checklist outside 招标投标法 works. -/
theorem publication_agrees_fulfil (r : Nat) (d : Option Nat) (ch : RuleGauge.Policy.Channel)
    (reservedLot : Bool) :
    smePublicationOK false reservedLot ch r 0 d =
      Fulfil.declarationPublication (enjoyedSupport reservedLot ch) false (d == some r) false := by
  cases e : enjoyedSupport reservedLot ch <;>
    cases d <;> simp [smePublicationOK, Fulfil.declarationPublication, e, pubTime]

/-! ## 46号第14条: marking reserved contracts -/

/-- How the contract was reached. 第8条（一）whole project or a reserved lot (and
    第7条 exclusive projects, which are reserved as a whole); 第8条（二）required
    consortium; 第8条（三）required subcontract; `deductionOnly`: a non-reserved
    lot where only 第9条 price channels apply; `none`: no SME measure. -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Measure where
  | wholeProject | reservedLot | jointRequired | subRequired | deductionOnly | none
  deriving DecidableEq, Repr

/-- 第14条第一句："应当明确标注本合同为中小企业预留合同". -/
@[legal_model] def contractMarked : Measure → Bool
  | .wholeProject | .reservedLot | .jointRequired | .subRequired => true
  | _ => false

/-- 第14条第二句: the joint or subcontract-intention agreement becomes part of the
    contract, only for the two required-arrangement measures. -/
@[legal_model] def agreementInContract : Measure → Bool
  | .jointRequired | .subRequired => true
  | _ => false

@[legal_model] def art14OK (m : Measure) (marked attached : Bool) : Bool :=
  (!contractMarked m || marked) && (!agreementInContract m || attached)

/-- Same answer as the checklist `Fulfil.reservationContractOK`. -/
theorem art14_agrees_fulfil (m : Measure) (marked attached : Bool) :
    art14OK m marked attached =
      Fulfil.reservationContractOK (contractMarked m) marked (agreementInContract m) attached := by
  cases m <;> cases marked <;> cases attached <;> rfl

/-- The same large+small consortium carries different contract duties: under a
    第8条（二）requirement it needs the mark and the agreement; as a 第9条第二款
    price-channel consortium in a non-reserved lot it needs neither. -/
theorem consortium_two_duties :
    art14OK .jointRequired false true = false ∧
    art14OK .jointRequired true false = false ∧
    art14OK .jointRequired true true = true ∧
    art14OK .deductionOnly false false = true := by decide

/-! ## 46号第16条: who assesses SME status in oversight, and the 10-day reply -/

/-- 第16条第一款: the department at the registration seat of the goods MANUFACTURER,
    or of the works/services SUPPLIER. Seats are opaque codes. -/
@[legal_model] def assessingSeat (s : Sector) (manufacturerSeat supplierSeat : Nat) : Nat :=
  match s with
  | .goods => manufacturerSeat
  | _ => supplierSeat

/-- 第16条第一款 covers 监督检查、投诉处理、行政处罚; evaluation is governed by the
    declaration (第11条), not by this assessment. -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Forum where | evaluation | inspection | complaint | penalty
  deriving DecidableEq, Repr

@[legal_model] def art16Applies : Forum → Bool
  | .evaluation => false
  | _ => true

/-- 第16条第一、二款: a county-or-higher SME department at the right seat, written
    reply within 10 working days of receiving the request (working-day indices). -/
@[legal_model] def assessmentReplyOK (s : Sector) (manufacturerSeat supplierSeat officeSeat : Nat)
    (countyOrAbove written : Bool) (received replied : Nat) : Bool :=
  Fulfil.assistanceReplyOK received replied
    (countyOrAbove && officeSeat == assessingSeat s manufacturerSeat supplierSeat) written

/-- A dealer of goods: the dealer's own seat is never the right one when it differs
    from the manufacturer's. -/
theorem goods_follow_maker (m sup r w : Nat) (hm : sup ≠ m) :
    assessmentReplyOK .goods m sup sup true true r w = false := by
  have : (sup == m) = false := by simpa using hm
  simp [assessmentReplyOK, Fulfil.assistanceReplyOK, assessingSeat, this]

/-- The 10th working day is in time, the 11th is late. -/
theorem reply_deadline (s : Sector) (m sup r : Nat) :
    assessmentReplyOK s m sup (assessingSeat s m sup) true true r (r + 10) = true ∧
    assessmentReplyOK s m sup (assessingSeat s m sup) true true r (r + 11) = false := by
  simp [assessmentReplyOK, Fulfil.assistanceReplyOK, Fulfil.onTime]

theorem evaluation_outside_16 : art16Applies .evaluation = false ∧ art16Applies .complaint = true :=
  ⟨rfl, rfl⟩

/-! ## 46号第22条、第25条: projects outside the 办法 -/

/-- 第22条 (对外援助; 另有资格资质规定) applied to the price channel. -/
@[legal_model] def scopedBenefit (foreignAid special : Bool) (s : Sector) (d : Nat)
    (reserved eligible partnership worksScoreOnly : Bool) : Fulfil.Treatment :=
  if foreignAid || special then .unavailable
  else Fulfil.benefitRange s d reserved eligible partnership worksScoreOnly

/-- 第22条 applied to reservation: an excluded project is outside 第7、8条. -/
@[legal_model] def scopedReserve (foreignAid special : Bool) (s : Sector) (t b d : Nat)
    (exceptional localOverride tenderLaw : Bool) : Fulfil.Reservation :=
  if foreignAid || special then .outside
  else Fulfil.classifyReserve s t b d exceptional localOverride tenderLaw

theorem excluded_nothing (fa sp : Bool) (h : (fa || sp) = true) (s : Sector) (t b d : Nat)
    (r e p w x l tl : Bool) :
    scopedBenefit fa sp s d r e p w = .unavailable ∧
    scopedReserve fa sp s t b d x l tl = .outside := by
  simp [scopedBenefit, scopedReserve, h]

/-- The date limb of `Fulfil.policyApplies` (第25条, 2021-01-01) coincides with the
    date at which `Fulfil.benefitRange` stops returning `versionReview`. -/
theorem date_gate_agrees (s : Sector) (d : Nat) (r e p w : Bool) :
    Fulfil.policyApplies false false d = false ↔
      Fulfil.benefitRange s d r e p w = .versionReview := by
  by_cases h : d < 20210101
  · have : Fulfil.benefitRange s d r e p w = .versionReview := by
      simp [Fulfil.benefitRange, h]
    simp [Fulfil.policyApplies, this]
    omega
  · have hn := Fulfil.benefit_no_sunset s d (by omega) r e p w
    simp [Fulfil.policyApplies, hn]
    omega

/-! ## 68号第一条: prison enterprise -/

/-- The owners listed in 68号第一条 (全部产权属于…), plus `other`. -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive PrisonOwner where
  | mojPrisonBureau | mojRehabBureau | mojCoalBureau
  | provPrisonBureau | provRehabBureau
  | cityPrison | compulsoryRehabCentre | rehabCentre
  | xpccPrisonBureau | xpccRehabBureau
  | other
  deriving DecidableEq, Repr

@[legal_model] def PrisonOwner.listed : PrisonOwner → Bool
  | .other => false
  | _ => true

/-- Issuers of the certificate. 68号第一条: "省级以上监狱管理局、戒毒管理局（含新疆
    生产建设兵团）"; a prison or rehab centre itself is not an issuer. -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive CertIssuer where
  | mojPrisonBureau | mojRehabBureau | provPrisonBureau | provRehabBureau
  | xpccPrisonBureau | xpccRehabBureau | cityPrison | other
  deriving DecidableEq, Repr

@[legal_model] def CertIssuer.provincialOrAbove : CertIssuer → Bool
  | .cityPrison | .other => false
  | _ => true

/-- "全部产权属于" the listed bodies: some positive holding, and every positive
    holding by a listed body (several listed bodies together are read as allowed). -/
@[legal_model] def whollyOwned (shares : List (PrisonOwner × Nat)) : Bool :=
  shares.any (fun x => 0 < x.2) && shares.all (fun x => x.2 == 0 || x.1.listed)

/-- 68号第一条 with ownership and issuer computed; recognition by 司法部 external. -/
@[legal_model] def prisonQualifies (recognised : Bool) (shares : List (PrisonOwner × Nat))
    (issuer : Option CertIssuer) : Bool :=
  RuleGauge.Policy.prisonEnterprise recognised (whollyOwned shares)
    (issuer.any CertIssuer.provincialOrAbove)

/-- Any positive outside holding, however small, defeats "全部产权". -/
theorem outside_share_fails (shares : List (PrisonOwner × Nat)) (n : Nat) (hn : 0 < n)
    (hm : (PrisonOwner.other, n) ∈ shares) (r : Bool) (i : Option CertIssuer) :
    prisonQualifies r shares i = false := by
  have : shares.all (fun x => x.2 == 0 || x.1.listed) = false := by
    apply List.all_eq_false.mpr
    exact ⟨_, hm, by simp [PrisonOwner.listed]; omega⟩
  simp [prisonQualifies, RuleGauge.Policy.prisonEnterprise, whollyOwned, this]

/-- A city prison may own the enterprise but cannot certify it; the provincial
    bureau can. 99% + 1% private fails. -/
theorem prison_examples :
    prisonQualifies true [(.cityPrison, 100)] (some .cityPrison) = false ∧
    prisonQualifies true [(.cityPrison, 100)] (some .provPrisonBureau) = true ∧
    prisonQualifies true [(.cityPrison, 60), (.provPrisonBureau, 40)] (some .xpccPrisonBureau) = true ∧
    prisonQualifies true [(.cityPrison, 99), (.other, 1)] (some .provPrisonBureau) = false ∧
    prisonQualifies true [(.cityPrison, 100)] none = false := by decide

/-! ## 68号第三条: uniforms, exam papers, textbooks -/

/-- 68号第三条第一句: 30% or more of the department's uniform budget reserved for
    prison enterprises (amounts in fen). -/
@[legal_model] def uniformReserveOK (uniformBudget reservedForPrison : Nat) : Bool :=
  decide (reservedForPrison ≤ uniformBudget ∧ 30 * uniformBudget ≤ 100 * reservedForPrison)

theorem uniform_boundary (u : Nat) :
    uniformReserveOK (100 * u) (30 * u) = true ∧
    (0 < u → uniformReserveOK (100 * u) (30 * u - 1) = false) := by
  constructor
  · simp [uniformReserveOK]; omega
  · intro h; simp [uniformReserveOK]; omega

/-- 68号第三条第二句: test-paper printing for 公务员考试、招生考试、等级考试、资格考试
    organised by provincial-or-higher departments is "原则上" bought within qualified
    prison enterprises. Departure (`justified`) is an external judgement. -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive ExamKind where | civilService | admission | grade | qualification | other
  deriving DecidableEq, Repr

@[legal_model] def examPrintingOK (provincialOrAbove : Bool) (k : ExamKind)
    (qualifiedPrisonSupplier justified : Bool) : Bool :=
  !(provincialOrAbove && k != .other) || qualifiedPrisonSupplier || justified

/-- 68号第三条第三句: the textbook share is set locally (`localPct`, external). -/
@[legal_model] def textbookOK (localPct : Option Nat) (total byPrison : Nat) : Option Bool :=
  localPct.map (fun p => decide (byPrison ≤ total ∧ p * total ≤ 100 * byPrison))

/-- 68号第二条第二句, 141号第三条第二句: amounts bought from prison enterprises
    and welfare units count in the SME statistics. One contract counts once
    whatever the number of identities. -/
@[legal_model] def smeStatAmount (contracts : List (RuleGauge.Policy.Marks × Nat)) : Nat :=
  ((contracts.filter (fun c => c.1.tier != .large)).map (·.2)).sum

theorem prison_counted (m : RuleGauge.Policy.Marks) (h : m.prison = true) (a : Nat) :
    smeStatAmount [(m, a)] = a := by
  have : m.deemed = true := by simp [RuleGauge.Policy.Marks.deemed, h]
  simp [smeStatAmount, RuleGauge.Policy.Marks.tier, this]

theorem stat_counts_once (m : RuleGauge.Policy.Marks) (a : Nat) :
    smeStatAmount [(m, a)] ≤ a := by
  simp only [smeStatAmount, List.filter]
  split <;> simp

theorem exam_examples :
    examPrintingOK true .civilService false false = false ∧
    examPrintingOK false .civilService false false = true ∧
    examPrintingOK true .civilService false true = true ∧
    textbookOK none 100 0 = none ∧ textbookOK (some 20) 100 19 = some false := by decide

/-! ## 141号第四条: non-tender methods for disability-employment policy -/

open RuleGauge.Route in
/-- 141号第四条: goods or services at or above the public-tender threshold, the
    policy need (external), "依法履行有关报批程序" read as the GPR 23 approval by a
    competent finance office. -/
@[legal_model] def welfareMethodOK (s : Subject) (budget threshold : Nat) (need : Bool) (a : Approval)
    (m : Method) : Bool :=
  m == .publicTender ||
    (s != .works && decide (threshold ≤ budget) && need && a.office.competent &&
      a.priorFinanceApproval)

open RuleGauge.Route in
/-- 141号第四条 stays inside GPR 23: whatever it permits, `gpr23Permits` with the
    policy ground permits too. -/
theorem welfare_within_gpr23 (s : Subject) (b t : Nat) (need : Bool) (a : Approval)
    (m : Method) (g : Grounds) (h : welfareMethodOK s b t need a m = true) :
    gpr23Permits s g need a m = true := by
  simp only [welfareMethodOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  simp only [gpr23Permits, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  rcases h with h | ⟨⟨⟨⟨_, _⟩, hn⟩, hc⟩, hp⟩
  · exact .inl h
  · exact .inr ⟨⟨.inr hn, hc⟩, hp⟩

open RuleGauge.Route in
/-- Works and projects below the threshold get nothing from 141号第四条. -/
theorem welfare_gates (b t : Nat) (need : Bool) (a : Approval) (m : Method)
    (hm : m ≠ .publicTender) (s : Subject) :
    welfareMethodOK .works b t need a m = false ∧
    (b < t → welfareMethodOK s b t need a m = false) := by
  have : (m == .publicTender) = false := by simpa using hm
  refine ⟨by simp [welfareMethodOK, this], fun h => ?_⟩
  simp [welfareMethodOK, this, Nat.not_le.mpr h]

open RuleGauge.Route in
/-- Not a gap (旧名 `welfare_method_gap`，review3 r4 问题6): 141号第四条 lets a
    finance office approve a non-tender method for the disability-employment need
    ("依法履行有关报批程序"), within GPR-023 ("可以**依法**采用公开招标以外的采购方式");
    the method chosen must still meet its own conditions (GPL-029…032, 74号第三条等),
    as for every GPR-023 case. So the approval alone does not carry competitive
    negotiation without a GPL-030 circumstance. This is the ordinary rule, the same
    answer as the withdrawn claim "只凭'执行政府采购政策'获批时找不到法定情形" in the
    lawyer checklist, not a conflict between the texts. -/
theorem welfare_method_needs_ground :
    let a : Approval := ⟨.cityOrHigher, true, true⟩
    welfareMethodOK .goods 5000000 1000000 true a .negotiation = true ∧
    aboveThresholdRoute .goods 5000000 1000000 default true a .negotiation = false := by
  refine ⟨by decide, ?_⟩
  have := (policy_case_has_no_method_ground .goods ⟨.cityOrHigher, true, true⟩ rfl rfl
    .negotiation).2 (by decide)
  simp [aboveThresholdRoute, this]

/-! ## 141号第七条: in force from 2017-10-01 -/

@[legal_model] def welfareInForce (d : Nat) : Bool := decide (20171001 ≤ d)

/-- The welfare mark only counts from 2017-10-01 (date key of the project). -/
@[legal_model] def marksAt (d : Nat) (m : RuleGauge.Policy.Marks) : RuleGauge.Policy.Marks :=
  if welfareInForce d then m else { m with welfare := false }

theorem welfare_date_boundary :
    let m : RuleGauge.Policy.Marks := { size := .large, welfare := true }
    (marksAt 20170930 m).tier = .large ∧ (marksAt 20171001 m).tier = .smallMicro := by decide

/-- Between 2017-10-01 and 2020-12-31 the welfare unit is deemed small/micro, but
    no 46号 band applies; the 181号 bands for those years are modelled in
    `Extern.Policy` (`validAt`, `welfare_interim_full`, `welfare_interim_rate`). -/
theorem welfare_before_46 (d : Nat) (h1 : 20171001 ≤ d) (h2 : d < 20210101)
    (m : RuleGauge.Policy.Marks) (sc : RuleGauge.Policy.Schedule) (s : Sector) :
    marksAt d m = m ∧ sc.valid s d = false := by
  refine ⟨by simp [marksAt, welfareInForce, h1], RuleGauge.Policy.pre_effective_invalid sc s d h2⟩

/-! ## 9号第六条: in force from 2019-04-01 -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive GreenRegime where | oldLists | catalogue
  deriving DecidableEq, Repr

/-- 9号第六条: from 2019-04-01 the category lists apply and the 22nd environmental
    list (财库〔2018〕70号) and 24th energy list (财库〔2018〕73号) stop. -/
@[legal_model] def greenRegime (d : Nat) : GreenRegime := if d < 20190401 then .oldLists else .catalogue

/-- Listing under 9号, or `none` for a date governed by the old lists (not modelled). -/
@[legal_model] def listingAt (d : Nat) (c : RuleGauge.Policy.Catalogue) (listed star : Bool) :
    Option RuleGauge.Policy.Listing :=
  match greenRegime d with
  | .oldLists => none
  | .catalogue => some (RuleGauge.Policy.listing c listed star)

theorem green_boundary (c : RuleGauge.Policy.Catalogue) (l s : Bool) :
    listingAt 20190331 c l s = none ∧
    listingAt 20190401 c l s = some (RuleGauge.Policy.listing c l s) := by
  simp [listingAt, greenRegime]

/-! ## 国办发〔2025〕34号: product standard, scope, accounting, disputes, date -/

/-- 附件1: a component at the accounting level (二级组件; an indivisible 一级组件
    counts as 二级; 一级 accounting is allowed when it suffices, external choice). -/
@[legal_model] structure Part where
  cost : Nat
  madeInChina : Bool
  deriving DecidableEq, Repr

/-- 附件1第二条: a component made in China counts with its whole cost, one made
    abroad counts zero. -/
@[legal_model] def domesticPartCost (ps : List Part) : Nat := ((ps.filter (·.madeInChina)).map (·.cost)).sum
@[legal_model] def allPartCost (ps : List Part) : Nat := (ps.map (·.cost)).sum

/-- 第一部分(二) formula: component cost made in China / product total cost ≥ the
    prescribed ratio (percent). `none`: no ratio yet fixed for the product. -/
@[legal_model] def ratioMet (required : Option Nat) (domestic productCost : Nat) : Bool :=
  match required with
  | none => true
  | some r => decide (0 < productCost ∧ r * productCost ≤ 100 * domestic)

/-- 第一部分 facts of one product. `transformed`: (一) 属性改变 in China (external).
    `productCost`: 附件1第三条 total cost from accounts (external).
    `keyMet`: (三) key components/processes, `none` when the product has no such
    requirement. -/
@[legal_model] structure ProductFacts where
  transformed : Bool
  parts : List Part := []
  productCost : Nat := 0
  required : Option Nat := none
  keyMet : Option Bool := none
  deriving DecidableEq, Repr

/-- 第一部分. Before a ratio is fixed for the product, a product meeting (一) is
    "视同本国产品" (第一部分(二)第二段). -/
@[legal_model] def isDomestic (p : ProductFacts) : Bool :=
  match p.required with
  | none => p.transformed
  | some _ => p.transformed && ratioMet p.required (domesticPartCost p.parts) p.productCost &&
      p.keyMet.getD true

theorem transformed_necessary (p : ProductFacts) (h : isDomestic p = true) :
    p.transformed = true := by
  unfold isDomestic at h
  split at h <;> simp_all

theorem transition_deems (p : ProductFacts) (h : p.required = none) :
    isDomestic p = p.transformed := by
  simp [isDomestic, h]

/-- All-or-nothing counting of 附件1第二条. -/
theorem part_cost_cons (q : Part) (ps : List Part) :
    domesticPartCost (q :: ps) = (if q.madeInChina then q.cost else 0) + domesticPartCost ps := by
  unfold domesticPartCost
  cases h : q.madeInChina <;> simp [List.filter, h]

theorem domestic_le_all (ps : List Part) : domesticPartCost ps ≤ allPartCost ps := by
  induction ps with
  | nil => simp [domesticPartCost, allPartCost]
  | cons q ps ih =>
    rw [part_cost_cons]
    have e : allPartCost (q :: ps) = q.cost + allPartCost ps := by simp [allPartCost]
    rw [e]
    split <;> omega

/-- Ratio boundary with a 60% requirement: 60/100 passes, 59/100 fails. -/
theorem ratio_boundary :
    isDomestic ⟨true, [⟨60, true⟩, ⟨40, false⟩], 100, some 60, none⟩ = true ∧
    isDomestic ⟨true, [⟨59, true⟩, ⟨41, false⟩], 100, some 60, none⟩ = false ∧
    isDomestic ⟨false, [⟨100, true⟩], 100, some 60, none⟩ = false := by decide

/-- Goods classes of 第二部分 (the nine excluded classes, then the rest). -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive GoodsClass where
  | buildings | relics | books | specialFloraFauna | agriculture | minerals
  | utilities | foodBeverageTobacco | intangible | otherGoods
  deriving DecidableEq, Repr

@[legal_model] def GoodsClass.excluded : GoodsClass → Bool
  | .otherGoods => false
  | _ => true

@[legal_model] def allGoodsClasses : List GoodsClass :=
  [.buildings, .relics, .books, .specialFloraFauna, .agriculture, .minerals,
   .utilities, .foodBeverageTobacco, .intangible, .otherGoods]

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive ProjectKind where | goods | services | works
  deriving DecidableEq, Repr

/-- Goods inside works projects under 第二部分 (律师核对清单第59条): `notCovered` = outside the
standard; `covered` = like goods projects (nine classes excluded); `pending` = the old `none`. -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive WorksGoods34 where
  | notCovered | covered | pending
  deriving DecidableEq, Repr

/-- 第二部分: the standard applies to goods "包括政府采购货物项目和服务项目中涉及的货物";
    goods inside works projects are not named. -/
-- 建议口径（律师清单第59条，待律师确认）：工程项目中的货物不适用34号本国产品标准（文义：第二部分只列货物项目和服务项目中的货物；优惠和排斥后果都不扩张）；另一读法：`works := .covered` 或 `.pending`（原来的待定）
@[legal_model] def standardApplies (k : ProjectKind) (c : GoodsClass)
    (works : WorksGoods34 := .notCovered) : Option Bool :=
  match k with
  | .works => match works with
    | .notCovered => some false
    | .covered => some (!c.excluded)
    | .pending => none
  | _ => some (!c.excluded)

theorem nine_excluded :
    (allGoodsClasses.filter GoodsClass.excluded).length = 9 ∧
    (∀ c : GoodsClass, c ∈ allGoodsClasses) := by
  refine ⟨by decide, fun c => by cases c <;> decide⟩

/-- 只是本项目定义的计算结果（review3 r4 问题7）：工程一行的 `some false` 就是参数默认
    `.notCovered` 写进去的，定理不证明原文的适用范围；原文依据是34号第二部分只列"政府
    采购货物项目和服务项目中涉及的货物"（律师清单第59条是本项目选的读法）。 -/
theorem scope_examples :
    standardApplies .services .otherGoods = some true ∧
    standardApplies .goods .foodBeverageTobacco = some false ∧
    standardApplies .works .otherGoods = some false ∧
    standardApplies .works .otherGoods .pending = none := by decide

/-- Bridge to `Policy.Product`: scope and status computed from the facts;
    out-of-scope or unspecified scope gives no domestic status. -/
@[legal_model] def toProduct (k : ProjectKind) (c : GoodsClass) (p : ProductFacts) : RuleGauge.Policy.Product :=
  { inScope := standardApplies k c == some true, domestic := isDomestic p, cost := p.productCost }

/-- Two ratios, two levels. The 80% test of 第三部分第二款 counts the WHOLE cost of
    each domestic product, imported components included; so an offer can earn 20%
    on its total quote while only half of its component cost is made in China. -/
theorem two_ratio_levels :
    let a : ProductFacts := ⟨true, [⟨50, true⟩, ⟨30, false⟩], 80, some 60, none⟩
    let b : ProductFacts := ⟨false, [⟨20, false⟩], 20, none, none⟩
    let o : RuleGauge.Policy.DomOffer :=
      { products := [toProduct .goods .otherGoods a, toProduct .goods .otherGoods b],
        declared := true }
    RuleGauge.Policy.domesticTreatment true o = .whole ∧
    domesticPartCost (a.parts ++ b.parts) * 2 = allPartCost (a.parts ++ b.parts) := by decide

/-- 附件2 注3-5: the declaration's 规定比例 / 关键组件 / 关键工序 entries may be blank
    before the corresponding requirement is in force; afterwards they must state it. -/
@[legal_model] structure DomDeclaration where
  factory : Bool
  ratio : Option Nat := none
  keyComponent : Bool := false
  keyProcess : Bool := false
  deriving DecidableEq, Repr

/-- 附件2. `keyComponentRequired`: 注4, the product's key-component requirement is in
    force; `keyProcessRequired`: 注5, its key-process requirement is in force. Each
    entry is judged under its own note. When `keyProcessRequired` is omitted it
    takes the value of `keyComponentRequired` (both requirements announced
    together); pass it whenever only one of them is in force. -/
-- 已修正：注4、注5 原先共用一个开关（两栏要么都须填、要么都可空），现按附件2注4、注5各自判断。
@[legal_model] def declarationFormOK (required : Option Nat) (keyComponentRequired : Bool) (d : DomDeclaration)
    (keyProcessRequired : Bool := keyComponentRequired) : Bool :=
  d.factory &&
  (match required with
   | none => true
   | some r => d.ratio == some r) &&
  (!keyComponentRequired || d.keyComponent) && (!keyProcessRequired || d.keyProcess)

/-- 注4、注5 are independent: with only the key-component requirement in force, a
    blank key-process entry is lawful, and vice versa. Reverse check: the old
    single switch refused the first declaration below. -/
theorem key_notes_independent :
    declarationFormOK none true { factory := true, keyComponent := true } (keyProcessRequired := false) = true ∧
    declarationFormOK none false { factory := true, keyProcess := true } (keyProcessRequired := true) = true ∧
    declarationFormOK none true { factory := true, keyComponent := true } (keyProcessRequired := true) = false ∧
    declarationFormOK none false { factory := true } (keyProcessRequired := true) = false := by decide

/-- Each in-force key entry is necessary on its own. -/
theorem key_entries_needed (req : Option Nat) (kc kp : Bool) (d : DomDeclaration)
    (h : declarationFormOK req kc d kp = true) :
    (kc = true → d.keyComponent = true) ∧ (kp = true → d.keyProcess = true) := by
  cases kc <;> cases kp <;> simp_all [declarationFormOK]

theorem blank_ratio_iff (k : Bool) (d : DomDeclaration) (h : d.ratio = none)
    (hf : d.factory = true) (hk : k = false) (req : Option Nat) :
    declarationFormOK req k d = true ↔ req = none := by
  cases req <;> simp [declarationFormOK, h, hf, hk]

/-- 第五部分 dispute rules. (一)1 assembled products: contracts, purchase records,
    manufacturing records etc. (`recordsProve`, external); (一)2 products made
    directly from raw materials: the factory address on the packaging, inside the
    customs territory (`packagingAddressInChina`, `none` if not provided). -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Make where | assembled | fromRawMaterial
  deriving DecidableEq, Repr

@[legal_model] structure DisputeEvidence where
  recordsProve : Bool := false
  packagingAddressInChina : Option Bool := none
  /-- (二) accounting data etc. provided for a ratio dispute. -/
  accountsProvided : Bool := false
  /-- (三) key processes: records showing completion in China. -/
  keyProcessRecords : Bool := false
  deriving DecidableEq, Repr

@[legal_model] def originSettled (m : Make) (e : DisputeEvidence) : Bool :=
  match m with
  | .assembled => e.recordsProve
  | .fromRawMaterial => e.packagingAddressInChina == some true

/-- 第五部分末段: unless the supplier and manufacturer prove the disputed point, the
    product does not keep the domestic preference. `ratioDisputed`: (二) dispute,
    decided by the finance department from the accounts with the 附件1 rules
    (`ratioMet`). `keyDisputed`: (三) dispute over whether a key PROCESS was
    completed in China, settled by records (`keyProcessRecords`).
    `keyComponentDisputed`: (三) dispute over where a key COMPONENT was made,
    settled "按照本通知第五条第（一）项规定的原则", i.e. `originSettled` applied to
    that component's own kind of manufacture (`keyMake`, default the product's)
    and evidence (`keyEvidence`, default the product's). -/
-- 已修正：关键组件争议原先只认工序记录，现按34号第五部分（三）适用（一）项原产地规则；关键工序仍凭记录。
@[legal_model] def keepsDomestic (m : Make) (e : DisputeEvidence) (p : ProductFacts)
    (originDisputed ratioDisputed keyDisputed : Bool)
    (keyComponentDisputed : Bool := false) (keyMake : Make := m)
    (keyEvidence : DisputeEvidence := e) : Bool :=
  (!originDisputed || originSettled m e) &&
  (!ratioDisputed || (e.accountsProvided &&
     ratioMet p.required (domesticPartCost p.parts) p.productCost)) &&
  (!keyComponentDisputed || originSettled keyMake keyEvidence) &&
  (!keyDisputed || e.keyProcessRecords)

/-- 第五部分（三）: a key-component dispute alone is decided exactly by the (一)
    origin rule for that component; process records play no part. -/
theorem key_component_by_origin (m km : Make) (e ke : DisputeEvidence) (p : ProductFacts) :
    keepsDomestic m e p false false false true km ke = originSettled km ke := by
  simp [keepsDomestic]

/-- Reverse check: a key component made from raw material, factory address in
    China on its packaging, no process records. The old rule (records only) lost
    this dispute; now it is kept. Process records alone no longer settle it. -/
theorem key_component_examples :
    keepsDomestic .assembled {} { transformed := true } false false false true
      .fromRawMaterial { packagingAddressInChina := some true } = true ∧
    keepsDomestic .assembled {} { transformed := true } false false false true
      .fromRawMaterial { keyProcessRecords := true } = false := by decide

theorem dispute_examples :
    originSettled .fromRawMaterial { packagingAddressInChina := some true } = true ∧
    originSettled .fromRawMaterial { recordsProve := true } = false ∧
    originSettled .assembled { packagingAddressInChina := some true } = false ∧
    originSettled .assembled { recordsProve := true } = true := by decide

/-- A product that loses the dispute loses the 20%: a single-product offer gets
    no domestic deduction. -/
theorem dispute_loss_no_preference (c d : Bool) (pr : RuleGauge.Policy.Product) (m : Make)
    (e : DisputeEvidence) (p : ProductFacts) (o r k : Bool)
    (h : keepsDomestic m e p o r k = false) :
    RuleGauge.Policy.domesticTreatment c
      { products := [{ pr with domestic := pr.domestic && keepsDomestic m e p o r k }],
        declared := d } = .none := by
  simp [RuleGauge.Policy.domesticTreatment, h]

/-- 34号末段: in force from 2026-01-01. The text does not say which project date
    counts (contrast 19号 "发布采购公告或者发出采购邀请"). `byAnnouncement` picks
    the reading; both are kept. -/
-- 建议口径（律师清单第58条，待律师确认）：按采购公告（或邀请）发出日判断34号是否适用（评审只能按采购文件写明的标准，公告时未施行的政策无从写入文件；与19号以"发布采购公告或者发出采购邀请"划界的写法一致）；另一读法：`byAnnouncement := false`（按评审日）
@[legal_model] def domesticInForce (announced evaluated : Nat) (byAnnouncement : Bool := true) : Bool :=
  decide (20260101 ≤ if byAnnouncement then announced else evaluated)

@[legal_model] def gatedDomestic (inForce competition : Bool) (o : RuleGauge.Policy.DomOffer) :
    RuleGauge.Policy.DomResult :=
  if inForce then RuleGauge.Policy.domesticTreatment competition o else .none

theorem before_34_none (a e : Nat) (b : Bool) (ha : a < 20260101) (he : e < 20260101)
    (c : Bool) (o : RuleGauge.Policy.DomOffer) :
    gatedDomestic (domesticInForce a e b) c o = .none := by
  cases b <;> simp [gatedDomestic, domesticInForce, Nat.not_le.mpr ha, Nat.not_le.mpr he]

/-- Gap: announced 2025-12-20, evaluated 2026-01-05 — the two readings differ. -/
theorem date_reading_matters :
    let d : RuleGauge.Policy.DomOffer := { products := [{ domestic := true }], declared := true }
    gatedDomestic (domesticInForce 20251220 20260105 true) true d = .none ∧
    gatedDomestic (domesticInForce 20251220 20260105 false) true d = .whole := by decide

/-! ## 46号第19条: failing to reserve or to deduct -/

/-- 第19条前半句 "采购人未按本办法规定为中小企业预留采购份额". `r` from
    `Fulfil.classifyReserve`; `exclusiveDone`: the project was in fact procured
    only from SMEs; amounts for an aggregate floor as in `Fulfil.reserveOK`.
    `none` where the applicable rule is itself unresolved. -/
@[legal_model] def reservationMissed (r : Fulfil.Reservation) (exclusiveDone : Bool)
    (suitable reserved micro : Nat) : Option Bool :=
  match r with
  | .outside | .exempt => some false
  | .exclusive => some (!exclusiveDone)
  | .aggregate f => some (!Fulfil.reserveOK suitable reserved micro f)
  | .checkVersion => none

/-- 第19条后半句 "未按照本办法规定要求实施价格扣除": the rate actually applied to an
    offer differs from the document's rate for its channel (too little or too much). -/
@[legal_model] def deductionMissed (sc : RuleGauge.Policy.Schedule) (ch : RuleGauge.Policy.Channel)
    (applied : Nat) : Bool :=
  applied != RuleGauge.Policy.grant sc ch

/-- 第19条: "属于未按照规定执行政府采购政策" = GPR 68(三) → GPL 71 (fine up to
    10万元 by GPR 66). The reservation limb names the purchaser only; the deduction
    limb names purchaser and agency (centralised purchasing bodies are agencies). -/
@[legal_model] def art19Effect (role : Contest.Office) (reservation deduction : Bool)
    (gain : Nat) (serious suspected : Bool) : Option Contest.OfficeEffect :=
  if (reservation && role == .buyer) || deduction then
    Contest.officeEffect role .ignoredPolicy gain serious suspected
  else none

theorem art19_effect_reg68 (role : Contest.Office) (res ded : Bool) (g : Nat) (s c : Bool)
    (h : ((res && role == .buyer) || ded) = true) :
    art19Effect role res ded g s c = some ⟨true, true, true, false, .optionalCap 100000, false⟩ := by
  simp [art19Effect, h, Contest.officeEffect, Contest.source]

theorem agency_not_named_for_reservation (g : Nat) (s c : Bool) :
    art19Effect .agent true false g s c = none ∧ art19Effect .center true false g s c = none := by
  simp [art19Effect]

/-- Counter-checks: a 10% schedule, a full-channel offer evaluated at 0 or a
    partner offer given the full rate are breaches; the right rate is not. -/
theorem deduction_examples :
    let sc : RuleGauge.Policy.Schedule := { full := 1000, partner := 400, partnerUsed := true }
    deductionMissed sc .full 0 = true ∧ deductionMissed sc .partner 1000 = true ∧
    deductionMissed sc .full 1000 = false ∧ deductionMissed sc .none 0 = false := by decide

theorem reservation_examples :
    reservationMissed .exclusive false 0 0 0 = some true ∧
    reservationMissed (.aggregate 30) true 1000 290 200 = some true ∧
    reservationMissed (.aggregate 30) true 1000 300 180 = some false ∧
    reservationMissed .checkVersion true 0 0 0 = none := by decide

/-! ## 46号第20条 (and 141号第二条第三款, 34号第四部分(二)): untrue declarations -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive FalseDeclaration where
  | noFinding
  | gpl77 (e : Contest.SupplierEffect)
  | tenderLaw
  deriving DecidableEq, Repr

/-- 第20条第一款: an untrue declaration "属于提供虚假材料谋取中标、成交" = GPL 77(一),
    the supplier act `falseBid true`. 第二款: for 招标投标法 works, 弄虚作假骗取中标
    under 招标投标法 (not modelled). -/
@[legal_model] def art20 (tenderWorks untrue : Bool) (gain : Nat) (serious crime : Bool) : FalseDeclaration :=
  if !untrue then .noFinding
  else if tenderWorks then .tenderLaw
  else .gpl77 (Contest.supplier [.falseBid true] {} gain serious crime)

/-- The consequences: 5‰–10‰ fine band, listed, 1–3 years' exclusion, award void
    (GPL 77第二款) — whether or not the declaration changed the outcome. -/
theorem untrue_declaration_effects (g : Nat) (s c : Bool) :
    ∃ e, art20 false true g s c = .gpl77 e ∧ e.fine = .fiveToTen ∧ e.listed = true ∧
      e.exclusion = some Contest.exclusionYears ∧ e.invalid = true := by
  refine ⟨_, rfl, ?_⟩
  simp [Contest.supplier, Contest.attractsBand, Contest.directInvalid, Contest.failedNotice]

theorem art20_routes (g : Nat) (s c : Bool) :
    art20 true true g s c = .tenderLaw ∧ art20 false false g s c = .noFinding := by
  simp [art20]

/-- The papers with an express liability clause routing to GPL 77: 46号第20条,
    141号第二条第三款 ("依照《政府采购法》第七十七条第一款"), 34号第四部分(二).
    68号 has none for the prison certificate (general GPL 77(一) still applies). -/
@[legal_model] def expressLiability : Paper → Bool
  | .prisonCertificate => false
  | _ => true

/-- 只是本项目定义的计算结果（review3 r4 问题7）：`expressLiability` 是按原文手写的表，
    定理只把表复述一遍，不是拿原文机器比对。原文核对：68号全文没有证明文件公开或不实
    追责的条款；46号第20条、141号第二条第三款、34号第四部分（二）有。68号没有专门条款
    不留空档：不实证明照样按法第77条第一款（一）"提供虚假材料谋取中标、成交"处理。 -/
theorem prison_only_without_clause (p : Paper) :
    expressLiability p = false ↔ p = .prisonCertificate := by
  cases p <;> simp [expressLiability]

end RuleGauge.Formal.Policy

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Formal.Policy

@[legal_model] def ruleCK2046005 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 5, "条文"⟩,
      "采购人在政府采购活动中应当合理确定采购项目的采购需求，不得以企业注册资本、资产总额、营业收入、从业人员、利润、纳税额等规模条件和财务指标作为供应商的资格要求或者评审因素，不得在企业股权结构、经营年限等方面对中小企业实行差别待遇或者歧视待遇。"⟩
    methods := [.literal, .systematic]
    conclusion := "六项规模指标作资格要求或评审因素一律禁止且与门槛数值无关；用于声明函等其他用途不受本条限制；与87号令第17条同答；股权结构经营年限差别待遇禁止"
    scopeNote := "仅剩判断：“等”字之外的指标是否属规模条件和财务指标、某条款是否构成对中小企业的差别待遇或歧视待遇、采购需求是否合理确定" }
  (
    @RuleGauge.Formal.Policy.sizeClauseVerdict,
    @RuleGauge.Formal.Policy.sizeClausesOK,
    @RuleGauge.Formal.Policy.SizeClause.scaleQualification,
    @RuleGauge.Formal.Policy.SizeClause.scaleScoring,
    @RuleGauge.Formal.Policy.SizeClause.ownershipBias,
    @RuleGauge.Formal.Policy.SizeClause.yearsBias)

@[legal_model] def ruleCK2046006 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 6, "条文"⟩,
      "主管预算单位应当组织评估本部门及所属单位政府采购项目，统筹制定面向中小企业预留采购份额的具体方案，对适宜由中小企业提供的采购项目和采购包，预留采购份额专门面向中小企业采购，并在政府采购预算中单独列示。符合下列情形之一的，可不专门面向中小企业预留采购份额：（一）法律法规和国家有关政策明确规定优先或者应当面向事业单位、社会组织等非企业主体采购的；（二）因确需使用不可替代的专利、专有技术，基础设施限制，或者提供特定公共服务等原因，只能从中小企业之外的供应商处采购的；（三）按照本办法规定预留采购份额无法确保充分供应、充分竞争，或者存在可能影响政府采购目标实现的情形；（四）框架协议采购项目；（五）省级以上人民政府财政部门规定的其他情形。除上述情形外，其他均为适宜由中小企业提供的情形。"⟩
    methods := [.literal, .systematic]
    conclusion := "五种可不预留情形与“适宜由中小企业提供”互补且穷尽；达限项目有任一情形即不预留，无情形则必入预留或待核"
    scopeNote := "仅剩判断：第二款（一）至（四）项事实（政策明定面向非企业主体、确需不可替代专利专有技术等、预留无法确保充分供应充分竞争、框架协议）、省级以上财政部门规定的其他情形的内容、项目是否适宜由中小企业提供；主管预算单位统筹方案的具体安排属裁量；（五）项须省级以上财政部门规定，市县规定不构成例外(city_rule_not_exception)" }
  (
    @RuleGauge.Formal.Policy.ReserveFacts.excepted,
    @RuleGauge.Formal.Policy.suitableForSME)

@[legal_model] def ruleCK2046013 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 13, "条文"⟩,
      "中标、成交供应商享受本办法规定的中小企业扶持政策的，采购人、采购代理机构应当随中标、成交结果公开中标、成交供应商的《中小企业声明函》。适用招标投标法的政府采购工程建设项目，应当在公示中标候选人时公开中标候选人的《中小企业声明函》。"⟩
    methods := [.literal, .systematic]
    conclusion := "享受扶持的中标成交供应商声明函随结果公开；招投标工程在候选人公示时公开(早于结果)；与141号、34号同为随结果公告，68号证明文件无公开规定"
    scopeNote := "仅剩判断：实际公开时点（外部核验）；招投标工程是否同时适用第1款原文未明，模型只按第2款；“享受扶持政策”读作中预留项目或取得价格扣除渠道" }
  (
    @RuleGauge.Formal.Policy.pubTime,
    @RuleGauge.Formal.Policy.enjoyedSupport,
    @RuleGauge.Formal.Policy.smePublicationOK)

@[legal_model] def ruleCK2046014 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 14, "条文"⟩,
      "对于通过预留采购项目、预留专门采购包、要求以联合体形式参加或者合同分包等措施签订的采购合同，应当明确标注本合同为中小企业预留合同。其中，要求以联合体形式参加采购活动或者合同分包的，应当将联合协议或者分包意向协议作为采购合同的组成部分。"⟩
    methods := [.literal, .systematic]
    conclusion := "四种预留措施签订的合同须标注预留合同，要求联合体或分包的另须把协议作为合同组成部分；非预留包的价格扣除联合体两项都不需要"
    scopeNote := "无（合同文本是否确有标注与附协议为事实输入）" }
  (
    @RuleGauge.Formal.Policy.contractMarked,
    @RuleGauge.Formal.Policy.agreementInContract,
    @RuleGauge.Formal.Policy.art14OK)

@[legal_model] def ruleCK2046016 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 16, "条文"⟩,
      "政府采购监督检查、投诉处理及政府采购行政处罚中对中小企业的认定，由货物制造商或者工程、服务供应商注册登记所在地的县级以上人民政府中小企业主管部门负责。中小企业主管部门应当在收到财政部门或者有关招标投标行政监督部门关于协助开展中小企业认定函后10个工作日内做出书面答复。"⟩
    methods := [.literal, .systematic]
    conclusion := "监督检查投诉处理行政处罚中由货物制造商或工程服务供应商注册地县级以上中小企业主管部门认定，收函后10个工作日内书面答复；评审中不适用"
    scopeNote := "仅剩判断：认定结论本身；工作日历由外部核定后输入(Contest.Calendar)" }
  (
    @RuleGauge.Formal.Policy.assessingSeat,
    @RuleGauge.Formal.Policy.art16Applies,
    @RuleGauge.Formal.Policy.assessmentReplyOK)

@[legal_model] def ruleCK2046022 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 22, "条文"⟩,
      "对外援助项目、国家相关资格或者资质管理制度另有规定的项目，不适用本办法。"⟩
    methods := [.literal, .systematic]
    conclusion := "对外援助及另有资格资质规定的项目既不预留也无价格扣除；施行日闸门与benefitRange一致"
    scopeNote := "仅剩判断：项目是否属对外援助、国家相关资格或资质管理制度是否另有规定" }
  (
    @RuleGauge.Formal.Policy.scopedBenefit,
    @RuleGauge.Formal.Policy.scopedReserve)

@[legal_model] def ruleCK1468001 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck1468" "财政部司法部关于政府采购支持监狱企业发展有关问题的通知", "2014-06-10", 1, "第一部分"⟩,
      "一、监狱企业是指由司法部认定的为罪犯、戒毒人员提供生产项目和劳动对象，且全部产权属于司法部监狱管理局、戒毒管理局、直属煤矿管理局，各省、自治区、直辖市监狱管理局、戒毒管理局，各地(设区的市)监狱、强制隔离戒毒所、戒毒康复所，以及新疆生产建设兵团监狱管理局、戒毒管理局的企业。监狱企业参加政府采购活动时，应当提供由省级以上监狱管理局、戒毒管理局(含新疆生产建设兵团)出具的属于监狱企业的证明文件。"⟩
    methods := [.literal, .systematic]
    conclusion := "全部产权属于所列监狱戒毒管理机关或单位(任何其他持股即不符)，证明文件须省级以上监狱/戒毒管理局(含兵团)出具，地市监狱可为产权人但不能出证"
    scopeNote := "仅剩判断：是否由司法部认定、是否为罪犯戒毒人员提供生产项目和劳动对象；多个所列单位共有产权按符合处理（原文“全部产权属于”未明共有）" }
  (
    @RuleGauge.Formal.Policy.PrisonOwner.listed,
    @RuleGauge.Formal.Policy.CertIssuer.provincialOrAbove,
    @RuleGauge.Formal.Policy.whollyOwned,
    @RuleGauge.Formal.Policy.prisonQualifies)

@[legal_model] def ruleCK1468003 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck1468" "财政部司法部关于政府采购支持监狱企业发展有关问题的通知", "2014-06-10", 3, "第三部分"⟩,
      "三、各地区、各部门要积极通过预留采购份额支持监狱企业。有制服采购项目的部门，应加强对政府采购预算和计划编制工作的统筹，预留本部门制服采购项目预算总额的30%以上，专门面向监狱企业采购。省级以上政府部门组织的公务员考试、招生考试、等级考试、资格考试的试卷印刷项目原则上应当在符合有关资质的监狱企业范围内采购。各地在免费教科书政府采购工作中，应当根据符合教科书印制资质的监狱企业情况，提出由监狱企业印刷的比例要求。"⟩
    methods := [.literal, .systematic]
    conclusion := "制服采购预算总额30%以上专门面向监狱企业；省级以上部门组织的四类考试试卷印刷原则上在有资质的监狱企业中采购；教科书按地方比例"
    scopeNote := "仅剩判断：“原则上”的例外是否成立、监狱企业是否符合有关资质、地方教科书印刷比例（地方规定）、制服采购预算总额口径" }
  (
    @RuleGauge.Formal.Policy.uniformReserveOK,
    @RuleGauge.Formal.Policy.examPrintingOK,
    @RuleGauge.Formal.Policy.textbookOK)

@[legal_model] def ruleCK1468002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck1468" "财政部司法部关于政府采购支持监狱企业发展有关问题的通知", "2014-06-10", 2, "第二部分"⟩,
      "二、在政府采购活动中，监狱企业视同小型、微型企业，享受预留份额、评审中价格扣除等政府采购促进中小企业发展的政府采购政策。向监狱企业采购的金额，计入面向中小企业采购的统计数据。"⟩
    methods := [.literal, .systematic]
    conclusion := "监狱企业视同小微享受价格扣除；模型只扣一次(类推141号第三条)；采购金额计入面向中小企业统计且一份合同只计一次"
    scopeNote := "仅剩判断：是否属监狱企业（见CK1468-001）；68号本条没有不重复享受的规定(141号有)，模型只扣一次(prison_overlap_silent)"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck17141" "关于促进残疾人就业政府采购政策的通知", "2017-10-01", 3, "第三部分"⟩,
      "三、在政府采购活动中，残疾人福利性单位视同小型、微型企业，享受预留份额、评审中价格扣除等促进中小企业发展的政府采购政策。向残疾人福利性单位采购的金额，计入面向中小企业采购的统计数据。残疾人福利性单位属于小型、微型企业的，不重复享受政策。"⟩, .companionNorm, "视同小微享受价格扣除且属小微的不重复享受；采购金额计入面向中小企业统计且一份合同只计一次"⟩] }
  @RuleGauge.Formal.Policy.smeStatAmount

@[legal_model] def ruleCK17141004 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck17141" "关于促进残疾人就业政府采购政策的通知", "2017-10-01", 4, "第四部分"⟩,
      "四、采购人采购公开招标数额标准以上的货物或者服务，因落实促进残疾人就业政策的需要，依法履行有关报批程序后，可采用公开招标以外的采购方式。"⟩
    methods := [.literal, .systematic]
    conclusion := "达到公开招标数额标准的货物服务因残疾人就业政策需要经报批可用公开招标以外方式；不超出GPR23；工程与未达标项目不适用"
    scopeNote := "仅剩判断：是否“因落实促进残疾人就业政策的需要”；本条只解决报批，所选方式仍须满足其自身条件（GPL29-32、74号第三条等，GPR-023“可以依法采用”），这是通常规则，不是空档(welfare_method_needs_ground)" }
  @RuleGauge.Formal.Policy.welfareMethodOK

@[legal_model] def ruleCK17141007 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck17141" "关于促进残疾人就业政府采购政策的通知", "2017-10-01", 7, "第七部分"⟩,
      "七、本通知自2017年10月1日起执行。"⟩
    methods := [.literal, .systematic]
    conclusion := "2017-10-01起残疾人福利性单位视同小微；2017-10-01至2020-12-31按181号幅度，2021年起按46号"
    scopeNote := "仅剩判断：按公告日还是其他日期判断执行（原文未写，模型取项目公告日）；2017-10-01至2020-12-31按181号第五条6%-10%编码，181号原文 https://www.ccgp.gov.cn/zcfg/mof/201310/t20131029_3587673.shtml" }
  (
    @RuleGauge.Formal.Policy.welfareInForce,
    @RuleGauge.Formal.Policy.marksAt)

@[legal_model] def ruleCK1909006 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck1909" "财政部发展改革委生态环境部市场监管总局关于调整优化节能产品、环境标志产品政府采购执行机制的通知", "2019-04-01", 6, "第六部分"⟩,
      "六、本通知自2019年4月1日起执行。"⟩
    methods := [.literal, .systematic]
    conclusion := "2019-04-01起按品目清单执行，财库〔2018〕70号、73号清单停止；此前按清单发布日与评审日选第二十一/二十二期环境标志、第二十三/二十四期节能清单，列入即认定（★为强制）"
    scopeNote := "仅剩判断：采购活动“开展”日与“进入评审环节”日的认定（模型取公告日与评审开始日，发布当日开展算发布之后）、具体型号是否列入某期清单附件1及所属品目是否带★（清单内容作输入）；9号第六条对2019-04-01前开展、此后评审的项目无过渡安排，返回待核（transition_1904_silent）；选期规则按73号/70号/17号/19号第四条，原文 https://www.ccgp.gov.cn/zcfg/mof/201808/t20180816_10491856.htm 、https://www.ccgp.gov.cn/zcfg/mof/201808/t20180813_10460452.htm 、https://www.ccgp.gov.cn/zcfg/mof/201802/t20180205_9557312.htm 、https://www.ccgp.gov.cn/zcfg/mof/201802/t20180205_9554411.htm ；2018-01-26（节能）/2018-01-30（环境标志）前开展的项目属更早期次，不属本行" }
  (
    @RuleGauge.Formal.Policy.greenRegime,
    @RuleGauge.Formal.Policy.listingAt)

@[legal_model] def ruleGB2534007 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gb2534" "国务院办公厅关于在政府采购中实施本国产品标准及相关政策的通知", "2026-01-01", 1, "附件1"⟩,
      "附件1中国境内生产的组件成本核算基本规则产品在中国境内生产的组件成本，一般按照其二级组件的相关成本进行核算。按照产品的一级组件进行成本核算能够满足中国境内生产的组件成本判定需求的，可以按照一级组件的相关成本进行核算。一、产品的一级组件是指直接组成产品的组件。产品的二级组件是指直接组成产品一级组件的组件。一级组件不可分解的，视同二级组件。二、二级组件在中国境内生产的，其全部成本计入中国境内生产的组件成本；二级组件不在中国境内生产的，其成本不计入中国境内生产的组件成本。"⟩
    methods := [.literal, .systematic]
    conclusion := "按二级组件核算，境内生产的组件全额计入、境外的不计；产品级80%测试按产品成本另算，与组件占比是两层口径"
    scopeNote := "仅剩判断：按一级组件核算是否“能够满足判定需求”（level_choice_both_ways 表明这一选择可升可降）、产品总成本与组件成本的会计数据；第四条另行规定尚未出台" }
  (
    @RuleGauge.Formal.Policy.domesticPartCost,
    @RuleGauge.Formal.Policy.allPartCost)

@[legal_model] def ruleGB2534001 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gb2534" "国务院办公厅关于在政府采购中实施本国产品标准及相关政策的通知", "2026-01-01", 1, "第一部分"⟩,
      "一、本国产品标准本国产品应当符合以下条件：（一）在中国境内生产产品应当在中国境内生产，即在中华人民共和国关境内实现从原材料、组件到产品的属性改变。属性改变是指经过制造、加工或者组装等工序，产生完全不同于原材料、组件的新产品，并具有新的名称和特征（用途）。属性改变不包括以下细微操作：1.为确保产品在运输或者储存期间保持某种状态而进行的操作；2.为产品运输或者销售进行的包装或者展示；3.在产品或者其包装上粘贴或者印刷品牌、标志、标识以及其他用于区别的标记；4.简单的上漆、磨光和分装；5.其他不属于属性改变的情形。（二）在中国境内生产的组件成本占比达到规定比例产品在中国境内生产的组件成本占比应当达到规定比例，计算公式为：财政部会同有关行业主管部门，分产品确定在中国境内生产的组件成本占比应当达到的规定比例。在分产品的中国境内生产的组件成本占比相关要求实施前，符合本通知第一条第（一）项条件的产品在政府采购活动中视同本国产品。（三）特定产品的关键组件、关键工序符合相关要求对特定产品，在符合本通知第一条第（一）项和第（二）项条件的基础上，应当符合财政部会同有关行业主管部门确定的其关键组件、关键工序在中国境内生产、完成等要求。"⟩
    methods := [.literal, .systematic]
    conclusion := "本国产品三项条件：境内属性改变为必要条件；组件成本占比公式(境内组件成本/产品总成本≥规定比例)；分产品比例出台前满足第(一)项即视同；特定产品关键组件工序"
    scopeNote := "仅剩判断：是否产生具有新名称和特征（用途）的新产品及第5项其他不属于属性改变的情形、关键组件工序是否在境内生产完成；分产品规定比例与关键组件工序要求尚未出台（出台后按ProductRule输入，最早2029-01-01生效）"
    supporting := [
      ⟨⟨⟨.pending "procurement-gb2534" "国务院办公厅关于在政府采购中实施本国产品标准及相关政策的通知", "2026-01-01", 1, "附件1"⟩,
      "附件1中国境内生产的组件成本核算基本规则产品在中国境内生产的组件成本，一般按照其二级组件的相关成本进行核算。按照产品的一级组件进行成本核算能够满足中国境内生产的组件成本判定需求的，可以按照一级组件的相关成本进行核算。一、产品的一级组件是指直接组成产品的组件。产品的二级组件是指直接组成产品一级组件的组件。一级组件不可分解的，视同二级组件。二、二级组件在中国境内生产的，其全部成本计入中国境内生产的组件成本；二级组件不在中国境内生产的，其成本不计入中国境内生产的组件成本。"⟩, .relatedProvision, "按二级组件核算，境内生产的组件全额计入、境外的不计；产品级80%测试按产品成本另算，与组件占比是两层口径"⟩] }
  (
    @RuleGauge.Formal.Policy.ratioMet,
    @RuleGauge.Formal.Policy.isDomestic)

@[legal_model] def ruleGB2534002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gb2534" "国务院办公厅关于在政府采购中实施本国产品标准及相关政策的通知", "2026-01-01", 2, "第二部分"⟩,
      "二、本国产品标准的适用范围本国产品标准适用于货物，包括政府采购货物项目和服务项目中涉及的货物。适用本国产品标准的货物具体是指《政府采购品目分类目录》中的货物类产品，但不包括其中的房屋和构筑物，文物和陈列品，图书和档案，特种动植物，农林牧渔业产品，矿与矿物，电力、城市燃气、蒸汽和热水、水，食品、饮料和烟草原料，无形资产。"⟩
    methods := [.literal, .systematic]
    conclusion := "适用于货物项目及服务项目中的货物，排除九类"
    scopeNote := "仅剩判断：产品归入《政府采购品目分类目录》哪一类；工程项目中的货物原文未列，默认不适用（律师清单第59条，standardApplies 参数 works := .notCovered），.covered 按货物项目算、.pending 返回未规定；scope_examples 只验算这一默认，不证明原文范围" }
  (
    @RuleGauge.Formal.Policy.GoodsClass.excluded,
    @RuleGauge.Formal.Policy.allGoodsClasses,
    @RuleGauge.Formal.Policy.standardApplies,
    @RuleGauge.Formal.Policy.toProduct)

@[legal_model] def ruleGB2534008 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gb2534" "国务院办公厅关于在政府采购中实施本国产品标准及相关政策的通知", "2026-01-01", 2, "附件2"⟩,
      "附件2关于符合本国产品标准的声明函本公司（单位）郑重声明，根据《国务院办公厅关于在政府采购中实施本国产品标准及相关政策的通知》（国办发〔2025〕34号）的规定，本公司（单位）提供的以下产品属于本国产品。具体情况如下：1.（产品名称1）1，生产厂为（厂名）2，厂址为（生产厂址）。（产品名称1）的中国境内生产的组件成本占比≥（规定比例）3。（产品名称1）的（关键组件）4在中国境内生产。（产品名称1）的（关键工序）5在中国境内完成。"⟩
    methods := [.literal, .systematic]
    conclusion := "声明函须填生产厂；规定比例、关键组件、关键工序各在本栏要求实施前可空，实施后须填"
    scopeNote := "仅剩判断：声明内容是否真实、厂名厂址是否与营业执照一致" }
  @RuleGauge.Formal.Policy.declarationFormOK

@[legal_model] def ruleGB2534005 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gb2534" "国务院办公厅关于在政府采购中实施本国产品标准及相关政策的通知", "2026-01-01", 5, "第五部分"⟩,
      "五、争议处理财政部门在政府采购投诉处理、监督检查中，对涉及本国产品标准争议事项的处理，按照政府采购相关法律法规规定等执行，必要时由有关部门或者专业机构对相关事项予以核实。"⟩
    methods := [.literal, .systematic]
    conclusion := "投诉监督检查中组装类凭合同记录、原材料直接制造类凭包装厂址证明境内生产；关键组件争议按同一原产地规则、关键工序争议凭记录；占比争议凭会计数据按附件1规则认定；举证不足不享受本国产品优惠"
    scopeNote := "仅剩判断：证明材料能否证明境内生产、关键工序记录是否充分、财政部门按会计数据的认定、是否影响采购结果及其处理；保密义务无可计算的触发或后果" }
  (
    @RuleGauge.Formal.Policy.originSettled,
    @RuleGauge.Formal.Policy.keepsDomestic)

@[legal_model] def ruleGB2534006 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gb2534" "国务院办公厅关于在政府采购中实施本国产品标准及相关政策的通知", "2026-01-01", 5, "施行段"⟩,
      "本通知自2026年1月1日起施行。"⟩
    methods := [.literal, .systematic]
    conclusion := "2026-01-01施行，之前一律不扣"
    scopeNote := "仅剩判断：无；按公告日还是评审日原文未写（19号写明公告日，34号未写），两种读法均已编码(date_reading_matters)" }
  (
    @RuleGauge.Formal.Policy.domesticInForce,
    @RuleGauge.Formal.Policy.gatedDomestic)

@[legal_model] def ruleCK2046019 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 19, "条文"⟩,
      "采购人未按本办法规定为中小企业预留采购份额，采购人、采购代理机构未按照本办法规定要求实施价格扣除或者价格分加分的，属于未按照规定执行政府采购政策，依照《中华人民共和国政府采购法》等国家有关规定追究法律责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "未按规定预留(专门面向或份额不达标)与价格扣除比例不符(少扣多扣)属未执行政府采购政策，接GPR68(三)→GPL71(10万元以下罚款)；预留一项只点名采购人"
    scopeNote := "仅剩判断：采购人实际是否按预留执行、实际扣除或加分比例（事实输入）、情节是否严重、是否涉嫌犯罪；责任人员处分与通报已含在 officeEffect 的 disciplineAndNotify" }
  (
    @RuleGauge.Formal.Policy.reservationMissed,
    @RuleGauge.Formal.Policy.deductionMissed,
    @RuleGauge.Formal.Policy.art19Effect)

@[legal_model] def ruleCK2046020 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 20, "条文"⟩,
      "供应商按照本办法规定提供声明函内容不实的，属于提供虚假材料谋取中标、成交，依照《中华人民共和国政府采购法》等国家有关规定追究相应责任。适用招标投标法的政府采购工程建设项目，投标人按照本办法规定提供声明函内容不实的，属于弄虚作假骗取中标，依照《中华人民共和国招标投标法》等国家有关规定追究相应责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "声明函不实即按GPL77(一)：5‰-10‰罚款、列入不良记录、1-3年禁入、中标成交无效；招投标工程转招标投标法；141号、34号同有明文，68号证明文件无"
    scopeNote := "仅剩判断：声明是否不实、罚款具体数额、违法所得、情节是否严重、是否构成犯罪、项目是否依法必须招标、是否给招标人造成损失；招标投标法第五十四条按1999年文本（2017年修正未改该条），同一不实声明走招标投标法较政府采购法轻(tender_route_lighter)；prison_only_without_clause 只是复述手写的 expressLiability 表，不是原文机器比对；68号无专门条款时不实证明仍按政府采购法第77条第一款（一）处理" }
  (
    @RuleGauge.Formal.Policy.art20,
    @RuleGauge.Formal.Policy.expressLiability)

end RuleGauge.Sources.Formal.Policy
