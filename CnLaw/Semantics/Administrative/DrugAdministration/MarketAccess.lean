import CnLaw.Semantics.Administrative.DrugAdministration.InspectionConclusion

/-!
# 《中华人民共和国药品管理法》从临床试验到假劣药增加赔偿
2019年8月26日修订，2019年12月1日起施行。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_b73ec9dabb2d468281d6c994b4bcdaf8.html

第19、26、78条区分试验同意、上市可能性和批准后的处理。
第33、61、76条分别查上市放行、网售和院内使用。第144条复用第98条两组事实。
各项只查本条指定条件。未核实或证据相互矛盾的单项事实填未定。
-/

namespace CnLaw.Semantics.DrugAdministration.MarketAccess
open CnLaw CnLaw.Organization CnLaw.Semantics.DrugAdministrationInspection

@[legal_auxiliary "三值析取的通用化简，不含法律判断"]
private theorem eitherYes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 试验种类、受理后的期间位置、限内通知事实。输出备案路径和默示同意是否触发。 -/
@[legal_model] def trial :
    LegalModel (FactStatus → Option Nat → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_007", "2019-12-01", 19, "1"⟩,
        "国务院药品监督管理部门应当自受理临床试验申请之日起六十个工作日内决定是否同意并通知临床试验申办者，逾期未通知的，视为同意。其中，开展生物等效性试验的，报国务院药品监督管理部门备案。"⟩
     methods := [.literal, .systematic]
     conclusion := "生物等效性试验走备案路径。一般申请在第六十个工作日届满后仍无限内通知才视为同意。"
     scopeNote := "只查备案分流与默示效果，不判明示决定内容、伦理审查或能否立即开试。"
     assumptions := ["0为受理时点，1至60表示相应工作日内，期限一过即进入61所示区间。备案路径不使用审批时钟。"]
     externalFacts := ["试验类别、受理和依法计入的工作日次序、是否在限内通知申办者。未核定受理或期间用空值。"] },
   fun bio day notified =>
     let expired := match day with
       | none => FactStatus.undetermined
       | some d => FactStatus.ofBool (decide (60 < d))
     (bio, bio.not.and (expired.and notified.not))⟩

theorem silence_iff (b n : FactStatus) (d : Nat) :
    (trial.expected b (some d) n).2 = .established ↔
      b = .negated ∧ 61 ≤ d ∧ n = .negated := by
  cases b <;> cases n <;> by_cases h : 60 < d <;>
    simp [trial, FactStatus.and, FactStatus.not, FactStatus.ofBool, h] <;> omega

theorem trial_boundary (n : FactStatus) :
    (trial.expected .negated (some 59) n).2 = .negated ∧
    (trial.expected .negated (some 60) n).2 = .negated ∧
    (trial.expected .negated (some 61) n).2 = n.not := by
  cases n <;> decide

theorem trial_routes (d : Option Nat) (n : FactStatus) :
    trial.expected .established d n = (.established, .negated) ∧
    (trial.expected .negated none n).2 =
      (if n = .established then .negated else .undetermined) := by
  cases n <;> exact ⟨rfl, rfl⟩

/-- 两种适应场景都须有显示疗效、能预测临床价值的试验数据。 -/
@[legal_model] def eligible :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_007", "2019-12-01", 26, "1"⟩,
        "对治疗严重危及生命且尚无有效治疗手段的疾病以及公共卫生方面急需的药品，药物临床试验已有数据显示疗效并能预测其临床价值的，可以附条件批准，并在药品注册证书中载明相关事项。"⟩
     methods := [.literal]
     conclusion := "严重危及生命且无有效疗法与公共卫生急需分列，两路共用数据条件。"
     scopeNote := "仅核可附条件批准的文义要件。是否批准和证书记载另查。"
     externalFacts := ["疾病严重危及生命、已有有效治疗手段、公共卫生急需、已有试验数据显示疗效、能预测临床价值。"] },
   fun severe treatment urgent efficacy predictive =>
     ((severe.and treatment.not).or urgent).and (efficacy.and predictive)⟩

theorem eligible_iff (s t u e p : FactStatus) :
    eligible.expected s t u e p = .established ↔
      ((s = .established ∧ t = .negated) ∨ u = .established) ∧
        e = .established ∧ p = .established := by
  cases t <;> simp [eligible, FactStatus.and_eq_established_iff, eitherYes, FactStatus.not]

/-- 以已获附条件批准的药品及其持有人为对象。
依次查持有人两项义务是否均履行、研究是否按期完成和主管部门处理义务。
研究完成事实按核查时点取值，逾期后补做不改写限内记录。 -/
@[legal_model] def followUp :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_007", "2019-12-01", 78, "1"⟩,
        "对附条件批准的药品，药品上市许可持有人应当采取相应风险管理措施，并在规定期限内按照要求完成相关研究；逾期未按照要求完成研究或者不能证明其获益大于风险的，国务院药品监督管理部门应当依法处理，直至注销药品注册证书。"⟩
     methods := [.literal]
     conclusion := "逾期未按要求完成研究与不能证明获益大于风险各自足以触发依法处理。"
     scopeNote := "须已有附条件批准。尚未到期且未完成时履行结果待定。处理方式不自动定为注销。"
     externalFacts := ["持有人采取相应风险管理措施、规定期限已过、限内已按要求完成研究、已认定不能证明获益大于风险。"] },
   fun risk expired completed failure =>
     let overdue := expired.and completed.not
     let study := completed.or (expired.not.and .undetermined)
     (risk.and study, study, overdue.or failure)⟩

theorem intervention_iff (r d c f : FactStatus) :
    (followUp.expected r d c f).2.2 = .established ↔
      (d = .established ∧ c = .negated) ∨ f = .established := by
  cases c <;> simp [followUp, eitherYes, FactStatus.and_eq_established_iff, FactStatus.not]

theorem pending_research (r f : FactStatus) :
    followUp.expected r .negated .negated f = (r.and .undetermined, .undetermined, f) ∧
    followUp.expected r .established .negated f = (.negated, .negated, .established) ∧
    followUp.expected r .established .established f = (r, .established, f) := by
  cases r <;> cases f <;> exact ⟨rfl, rfl, rfl⟩

/-- 持有人拟放行同一批已出厂放行的药品。分别查必要条件和标准不符的禁止。 -/
@[legal_model] def releaseCheck :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_007", "2019-12-01", 33, "1"⟩,
        "药品上市许可持有人应当建立药品上市放行规程，对药品生产企业出厂放行的药品进行审核，经质量受权人签字后方可放行。不符合国家药品标准的，不得放行。"⟩
     methods := [.literal]
     conclusion := "规程、审核、事先签字及符合国家药品标准共同纳入检查，另列标准不符的禁止。"
     scopeNote := "仅核本条所列事项，不据此签发许可。"
     externalFacts := ["建立上市放行规程、已审核、质量受权人已在放行前签字、符合国家药品标准。"] },
   fun procedure reviewed signed conforms =>
     (FactStatus.all [procedure, reviewed, signed, conforms], conforms.not)⟩

theorem release_iff (p r s c : FactStatus) :
    (releaseCheck.expected p r s c).1 = .established ↔
      p = .established ∧ r = .established ∧ s = .established ∧ c = .established := by
  simp [releaseCheck, FactStatus.all, FactStatus.and_eq_established_iff]

theorem standard_veto (p r s : FactStatus) :
    releaseCheck.expected p r s .negated = (.negated, .established) := by
  cases p <;> cases r <;> cases s <;> rfl


/-- 第61条第2款七类药品和“等”所及的其他国家特殊管理药品。 -/
@[legal_model, legal_non_action] inductive SpecialDrug where
  | vaccine
  | bloodProduct
  | narcotic
  | psychotropic
  | medicalToxic
  | radioactive
  | precursor
  | otherSpecial
  deriving DecidableEq, Repr

@[legal_model] def specialScope : LegalModel (List SpecialDrug) :=
  ⟨{ source := ⟨⟨.registered "cn_04_007", "2019-12-01", 61, "2"⟩,
        "疫苗、血液制品、麻醉药品、精神药品、医疗用毒性药品、放射性药品、药品类易制毒化学品等国家实行特殊管理的药品不得在网络上销售。"⟩
     methods := [.literal]
     conclusion := "七类明列对象及其他由国家实行特殊管理的药品受禁售限制。"
     scopeNote := "其他项须有特殊管理依据，处方属性本身不能替代该依据。"
     externalFacts := ["品种归属与国家特殊管理范围。"] },
   [.vaccine, .bloodProduct, .narcotic, .psychotropic, .medicalToxic, .radioactive,
    .precursor, .otherSpecial]⟩

@[legal_model] def specialTerms : LegalModel.EnumerationMapping specialScope where
  entries := [("疫苗", [.vaccine]), ("血液制品", [.bloodProduct]), ("麻醉药品", [.narcotic]),
    ("精神药品", [.psychotropic]), ("医疗用毒性药品", [.medicalToxic]),
    ("放射性药品", [.radioactive]), ("药品类易制毒化学品", [.precursor]),
    ("等国家实行特殊管理的药品", [.otherSpecial])]

@[legal_model] def onlineBreach :
    LegalModel (FactStatus → (SpecialDrug → FactStatus) → FactStatus) :=
  ⟨{ source := specialScope.reading.source
     methods := [.literal]
     conclusion := "网络销售且任一特殊管理类别成立即触及本款禁止。"
     scopeNote := "仅核本款，未触及不推出可合法网售。"
     externalFacts := ["网络销售事实和各类归属，未能查清其他特殊管理范围时该项待定。"] },
   fun online belongs =>
     online.and (specialScope.expected.foldr (fun k acc => (belongs k).or acc) .negated)⟩

theorem online_iff (o : FactStatus) (b : SpecialDrug → FactStatus) :
    onlineBreach.expected o b = .established ↔
      o = .established ∧ ∃ k ∈ specialScope.expected, b k = .established := by
  change o.and (specialScope.expected.foldr _ .negated) = .established ↔ _
  rw [FactStatus.and_eq_established_iff]
  apply and_congr_right
  intro _
  generalize specialScope.expected = xs
  induction xs with
  | nil => simp
  | cons k xs ih => simp [eitherYes, ih]

theorem open_scope (x : FactStatus) :
    onlineBreach.expected .established (fun k => if k = .otherSpecial then x else .negated) = x := by
  cases x <;> decide

/-- 第76条仅核院内使用的检验、处方和地点要求，另核市场销售。 -/
@[legal_model] def localUse : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_007", "2019-12-01", 76, "2"⟩,
        "医疗机构配制的制剂应当按照规定进行质量检验；合格的，凭医师处方在本单位使用。"⟩
     methods := [.literal]
     conclusion := "按规定检验合格、凭医师处方、在本单位使用三项缺一不可。"
     scopeNote := "限医疗机构自配制剂的本单位使用路径，调剂另查。"
     externalFacts := ["依规检验合格、凭医师处方、使用地点属本单位。"] },
   fun passed prescription localSite => passed.and (prescription.and localSite)⟩

@[legal_model] def preparation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_007", "2019-12-01", 76, "3"⟩,
        "医疗机构配制的制剂不得在市场上销售。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨localUse.reading.source, .relatedProvision, "院内使用要求不能解除市场销售禁令。"⟩]
     conclusion := "分列院内使用要件和市场销售禁令的遵守情况，前者成立不推定后者成立。"
     scopeNote := "同一品种可有多次处置。院外使用不自动等于市场销售。"
     externalFacts := ["同一制剂的院内使用条件和另行市场销售事实。"] },
   fun passed rx site sold => (localUse.expected passed rx site, sold.not)⟩

theorem local_iff (p r l s : FactStatus) :
    (preparation.expected p r l s).1 = .established ↔
      p = .established ∧ r = .established ∧ l = .established := by
  simp [preparation, localUse, FactStatus.and_eq_established_iff]

theorem separate_sale (s : FactStatus) :
    preparation.expected .established .established .established s = (.established, s.not) ∧
    preparation.expected .established .established .negated s = (.negated, s.not) := by
  exact ⟨rfl, rfl⟩

/-- 同一行为人、同一药品、同一认知时点。两组分类均沿用第98条的逐项核定。 -/
@[legal_model] structure Claim where
  fake : FakeDrugFacts
  substandard : SubstandardDrugFacts
  produced : FactStatus
  sold : FactStatus
  used : FactStatus
  knew : FactStatus
  victim : FactStatus
  closeRelative : FactStatus

/-- 分列客观定性与行为、明知的组合，以及请求人身份核对后的结果。 -/
@[legal_model] def claimCheck : LegalModel (Claim → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_007", "2019-12-01", 144, "3"⟩,
        "生产假药、劣药或者明知是假药、劣药仍然销售、使用的，受害人或者其近亲属除请求赔偿损失外，还可以请求支付价款十倍或者损失三倍的赔偿金；增加赔偿的金额不足一千元的，为一千元。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨fakeDrugItems.reading.source, .relatedProvision, "第98条第2款假药四项。"⟩,
       ⟨substandardDrugItems.reading.source, .relatedProvision, "第98条第3款劣药七项。"⟩]
     conclusion := "生产一支不另加明知，销售或使用一支要求明知。请求人为受害人或其近亲属。"
     scopeNote := "仅查本款文义要件。身份不符或未核定时请求判断待定，不判个案胜诉、抗辩或赔偿总额。"
     assumptions := ["两类定性均被否定却输入明知为假劣药时，证据冲突，两个结果均待定。"]
     externalFacts := ["假药、劣药各项事实，生产、销售、使用及明知事实，受害人或其近亲属资格。"] },
   fun c =>
     let quality := (fakeDrugStatus c.fake).or (substandardDrugStatus c.substandard)
     let conduct := c.produced.or (c.knew.and (c.sold.or c.used))
     let result := if quality = .negated ∧ c.knew = .established then
         FactStatus.undetermined else quality.and conduct
     (result, if c.victim.or c.closeRelative = .established then result else .undetermined)⟩

theorem claim_iff (c : Claim) :
    (claimCheck.expected c).2 = .established ↔
      (c.victim = .established ∨ c.closeRelative = .established) ∧
      (fakeDrugStatus c.fake = .established ∨ substandardDrugStatus c.substandard = .established) ∧
      (c.produced = .established ∨ c.knew = .established ∧
        (c.sold = .established ∨ c.used = .established)) := by
  simp only [claimCheck, eitherYes]
  split
  · split <;> simp_all [FactStatus.and_eq_established_iff, eitherYes, FactStatus.or_eq_negated_iff]
  · simp_all

theorem claimant_unknown (c : Claim) (v : c.victim ≠ .established)
    (r : c.closeRelative ≠ .established) :
    (claimCheck.expected c).2 = .undetermined := by
  simp [claimCheck, eitherYes, v, r]

theorem conflicting_knowledge (c : Claim) (a : fakeDrugStatus c.fake = .negated)
    (b : substandardDrugStatus c.substandard = .negated) (h : c.knew = .established) :
    claimCheck.expected c = (.undetermined, .undetermined) := by
  simp [claimCheck, a, b, h, FactStatus.or]

/-- 先对乘积（分）判是否补足，保留恰好达到下限时未补足这一事实。 -/
@[legal_model] def floorCheck : LegalModel (Nat → Bool × Nat) :=
  ⟨{ source := claimCheck.reading.source
     methods := [.literal]
     conclusion := "不足一千元才补足。恰为一千元时保留原数。"
     scopeNote := "只作用于增加赔偿额，布尔值标明是否补足。"
     externalFacts := ["已按所选路径计算的增加赔偿原数，单位分。"] },
   fun x => if x < 100000 then (true, 100000) else (false, x)⟩

/-- 两种选择分别给数。缺失的基数不当作零。 -/
@[legal_model] def alternatives :
    LegalModel (Claim → Option Nat → Option Nat → Option Nat × Option Nat) :=
  ⟨{ source := claimCheck.reading.source
     methods := [.literal]
     conclusion := "文义要件成立后分别按价款十倍和损失三倍计增加赔偿，逐路适用下限。"
     scopeNote := "仅为请求测算，不相加、不自动择高。无数值不表示免赔。"
     externalFacts := ["请求要件事实，核定价款及损失（分），未知基数用空值。"] },
   fun c price loss =>
     if (claimCheck.expected c).2 = .established then
       (price.map fun p => (floorCheck.expected (10 * p)).2,
        loss.map fun l => (floorCheck.expected (3 * l)).2)
     else (none, none)⟩

theorem floor_iff (x : Nat) :
    (floorCheck.expected x).1 = true ↔ x ≤ 99999 := by
  simp [floorCheck]
  split <;> simp <;> omega

theorem amounts (c : Claim) (h : (claimCheck.expected c).2 = .established) (p l : Nat) :
    alternatives.expected c (some p) (some l) =
      (some (max 100000 (10 * p)), some (max 100000 (3 * l))) := by
  simp [alternatives, h, floorCheck]
  split <;> split <;> simp <;> omega

theorem no_estimate (c : Claim) (p l : Option Nat) :
    ((alternatives.expected c p l).1 = none ↔
      (claimCheck.expected c).2 ≠ .established ∨ p = none) ∧
    ((alternatives.expected c p l).2 = none ↔
      (claimCheck.expected c).2 ≠ .established ∨ l = none) := by
  by_cases h : (claimCheck.expected c).2 = .established <;> simp [alternatives, h]

theorem threshold_steps (c : Claim) (h : (claimCheck.expected c).2 = .established) :
    alternatives.expected c (some 9999) (some 33333) = (some 100000, some 100000) ∧
    alternatives.expected c (some 10000) (some 33334) = (some 100000, some 100002) ∧
    alternatives.expected c (some 10001) (some 33335) = (some 100010, some 100005) := by
  rw [amounts c h, amounts c h, amounts c h]
  decide

-- 同一批过期药，生产者与仅销售者的明知要求不同。近亲属资格已核实。
example :
    let c : Claim :=
      ⟨⟨.negated, .negated, .negated, .negated⟩,
       ⟨.negated, .negated, .negated, .negated, .established, .negated, .negated⟩,
       .negated, .established, .negated, .undetermined, .negated, .established⟩
    (claimCheck.expected c).2 = .undetermined ∧
    alternatives.expected { c with produced := .established } (some 0) (some 1) =
      (some 100000, some 100000) ∧
    alternatives.expected { c with knew := .established } none (some 40000) =
      (none, some 120000) ∧
    alternatives.expected { c with knew := .negated } (some 20000) (some 40000) =
      (none, none) := by decide

example : floorCheck.expected 99999 = (true, 100000) ∧
    floorCheck.expected 100000 = (false, 100000) ∧
    floorCheck.expected 100001 = (false, 100001) := by decide

-- 单独防止计算保持不变、法源错移到相邻条款。两项第76条判断的款次必须不同。
example :
    [trial.reading.source, eligible.reading.source, releaseCheck.reading.source,
     onlineBreach.reading.source, localUse.reading.source, preparation.reading.source,
     followUp.reading.source, alternatives.reading.source].map
      (fun src => (src.provision.article, src.provision.paragraph)) =
    [(19, "1"), (26, "1"), (33, "1"), (61, "2"), (76, "2"), (76, "3"),
     (78, "1"), (144, "3")] := by rfl

end CnLaw.Semantics.DrugAdministration.MarketAccess
