import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国教育法》办学条件、收费、救济与财政保障
2021-04-29 第三次修正，2021-04-30 施行。
https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html

第26、27条核同一设立方案，第30、78条核同一笔收费，第43条核同一受教育者，
第56条核同级政府可比数据。各节限定法定主体，事实缺证或证据相抵记未定。
否定只针对所问条件，不作整体许可、免责或诉讼受理判断。
-/
namespace CnLaw.Semantics.Education.Duties
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立条件，供不同事实组合的证明复用"]
private theorem either (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

/-! ## 设立方案 -/

@[legal_model, legal_non_action] inductive Resource where
  | fiscal | donated
  deriving DecidableEq

@[legal_model] def resources : LegalModel (List Resource) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ 26 "4"
       "以财政性经费、捐赠资产举办或者参与举办的学校及其他教育机构不得设立为营利性组织。"
     methods := [.literal]
     conclusion := "两类资源分别核对，举办和参与举办均受限制。"
     scopeNote := "只查学校及其他教育机构设立为营利性组织的本款禁令。"
     externalFacts := ["各类资源是否用于举办、是否用于参与举办，拟设组织是否营利。"] },
   [.fiscal, .donated]⟩

@[legal_model] def resourceTerms : LegalModel.EnumerationMapping resources :=
  { entries := [("财政性经费", [.fiscal]), ("捐赠资产", [.donated])] }

/-- 分别返回禁令适用、方案违反禁令。普通受赠不自动计作参与举办。 -/
@[legal_model] def profitBan :
    LegalModel ((Resource → FactStatus) → (Resource → FactStatus) → FactStatus →
      FactStatus × FactStatus) :=
  ⟨resources.reading, fun founded joined profit =>
    let ban := resources.expected.foldr
      (fun r rest => ((founded r).or (joined r)).or rest) .negated
    (ban, ban.and profit)⟩

theorem violation_iff (f j : Resource → FactStatus) (p : FactStatus) :
    (profitBan.expected f j p).2 = .established ↔
      ((f .fiscal = .established ∨ j .fiscal = .established) ∨
       (f .donated = .established ∨ j .donated = .established)) ∧ p = .established := by
  simp only [profitBan, resources, List.foldr, FactStatus.and_eq_established_iff,
    either, reduceCtorEq, or_false]

theorem unknown_participation (p : FactStatus) :
    profitBan.expected (fun _ => .negated) (fun _ => .undetermined) p =
      (.undetermined, if p = .negated then .negated else .undetermined) := by
  cases p <;> decide

@[legal_model, legal_non_action] inductive Requirement where
  | governance | teachers | premises | finance
  deriving DecidableEq

@[legal_model] def requirements : LegalModel (List Requirement) :=
  ⟨{ source := resources.reading.source.atPosition 27 "1"
       "设立学校及其他教育机构，必须具备下列基本条件："
     methods := [.literal]
     conclusion := "必须具备统领四项，各项和项内并列条件均不可替代。"
     scopeNote := "只核基本条件，不判断设立手续。第三项的等保留适用标准要求的其他条件。"
     supporting := [
       ⟨resources.reading.source.atPosition 27 "1.1" "（一）有组织机构和章程；", .relatedProvision, "组织与章程。"⟩,
       ⟨resources.reading.source.atPosition 27 "1.2" "（二）有合格的教师；", .relatedProvision, "师资资格。"⟩,
       ⟨resources.reading.source.atPosition 27 "1.3" "（三）有符合规定标准的教学场所及设施、设备等；", .relatedProvision, "办学物质条件。"⟩,
       ⟨resources.reading.source.atPosition 27 "1.4" "（四）有必备的办学资金和稳定的经费来源。", .relatedProvision, "资金与来源。"⟩]
     externalFacts := ["各项是否具备，场所、设施、设备及其他适用要求是否达标。"] },
   [.governance, .teachers, .premises, .finance]⟩

@[legal_model] def requirementTerms : LegalModel.EnumerationMapping requirements :=
  { entries := [("有组织机构和章程", [.governance]), ("有合格的教师", [.teachers]),
      ("有符合规定标准的教学场所及设施、设备等", [.premises]),
      ("有必备的办学资金和稳定的经费来源", [.finance])] }

@[legal_model] structure Plan where
  organization : FactStatus
  charter : FactStatus
  qualifiedTeachers : FactStatus
  site : FactStatus
  facilities : FactStatus
  equipment : FactStatus
  /-- 其余适用标准均满足，无其他要求时成立。 -/
  remainingStandards : FactStatus
  necessaryFunds : FactStatus
  stableSource : FactStatus

@[legal_model] def basics : LegalModel (Plan → FactStatus) :=
  ⟨requirements.reading, fun p =>
    let check : Requirement → FactStatus
      | .governance => p.organization.and p.charter
      | .teachers => p.qualifiedTeachers
      | .premises => p.site.and (p.facilities.and (p.equipment.and p.remainingStandards))
      | .finance => p.necessaryFunds.and p.stableSource
    requirements.expected.foldr (fun r rest => (check r).and rest) .established⟩

theorem basics_iff (p : Plan) :
    basics.expected p = .established ↔
      (p.organization = .established ∧ p.charter = .established) ∧
      p.qualifiedTeachers = .established ∧
      (p.site = .established ∧ p.facilities = .established ∧
        p.equipment = .established ∧ p.remainingStandards = .established) ∧
      p.necessaryFunds = .established ∧ p.stableSource = .established := by
  simp only [basics, requirements, List.foldr, FactStatus.and_eq_established_iff, and_true]

/-- 四项齐备仍可能违反营利禁令。只改变经费来源的稳定性，第四项即无法确认。 -/
theorem conditions_and_ban (f : Resource → FactStatus) :
    let p : Plan := ⟨.established, .established, .established, .established, .established,
      .established, .established, .established, .established⟩
    let j : Resource → FactStatus := fun | .fiscal => .negated | .donated => .established
    basics.expected p = .established ∧
    (profitBan.expected f j .established).2 = .established ∧
    basics.expected { p with stableSource := .undetermined } = .undetermined ∧
    basics.expected { p with stableSource := .negated } = .negated := by
  dsimp only
  refine ⟨rfl, (violation_iff ..).2 ⟨.inr (.inr rfl), rfl⟩, rfl, rfl⟩

/-! ## 学校及其他教育机构已实际收取的一笔费用 -/

@[legal_model] def feeDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := resources.reading.source.atPosition 30 "1.5" "（五）遵照国家有关规定收取费用并公开收费项目；"
     methods := [.literal]
     conclusion := "收费符合国家有关规定与项目公开必须同时成立。"
     scopeNote := "核该项义务的履行，不由公开推定收费合规。"
     supporting := [⟨resources.reading.source.atPosition 30 "1" "学校及其他教育机构应当履行下列义务：",
       .relatedProvision, "义务主体。"⟩]
     externalFacts := ["收费符合国家有关规定、收费项目已公开。"] },
   fun compliant published => compliant.and published⟩

theorem fee_duty_iff (c p : FactStatus) :
    feeDuty.expected c p = .established ↔ c = .established ∧ p = .established :=
  FactStatus.and_eq_established_iff c p

@[legal_model, legal_non_action] inductive Department where
  | education | otherCompetent
  deriving DecidableEq

@[legal_model] def departments : LegalModel (List Department) :=
  ⟨{ source := resources.reading.source.atPosition 78 "1"
       "由教育行政部门或者其他有关行政部门责令退还所收费用；"
     methods := [.literal]
     conclusion := "教育行政部门和其他有关行政部门均在列，其他部门须有相应职权。"
     scopeNote := "只查同一被查询机关，不决定管辖优先顺序。" },
   [.education, .otherCompetent]⟩

@[legal_model] def departmentTerms : LegalModel.EnumerationMapping departments :=
  { entries := [("教育行政部门", [.education]), ("其他有关行政部门", [.otherCompetent])] }

@[legal_model, legal_non_action] inductive Person where
  | supervisor | otherResponsible
  deriving DecidableEq

@[legal_model] def persons : LegalModel (List Person) :=
  ⟨{ source := resources.reading.source.atPosition 78 "1"
       "对直接负责的主管人员和其他直接责任人员，依法给予处分。"
     methods := [.literal]
     conclusion := "两类人员均须追究，逐人核实直接责任。"
     scopeNote := "只查同一人在同一收费事项中的身份，不推定主管人员一律直接负责。" },
   [.supervisor, .otherResponsible]⟩

@[legal_model] def personTerms : LegalModel.EnumerationMapping persons :=
  { entries := [("直接负责的主管人员", [.supervisor]), ("其他直接责任人员", [.otherResponsible])] }

/-- 同一对象被同时归入本类和其他类时身份冲突。若一项已证、另一项未知，
已有的肯定依据仍有效。无肯定依据则对该对象保持未定。 -/
@[legal_model] def byRole (roles : List α) (q : α → FactStatus) (trigger : FactStatus) : FactStatus :=
  if (roles.filter (fun a => q a == .established)).length = 1 then trigger else .undetermined

/-- 分别核责令退费事由、所查机关的责令依据、所查人员的处分条件。
机关不在列或人员身份未核准时不裁断其权限或责任。 -/
@[legal_model] def feeConsequences :
    LegalModel (FactStatus → FactStatus → (Department → FactStatus) → (Person → FactStatus) →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := resources.reading.source.atPosition 78 "1"
       "学校及其他教育机构违反国家有关规定向受教育者收取费用的，"
     methods := [.literal]
     conclusion := "收费对象和违规事实共同触发退费。对每个机关和个人另核身份，其他类与前一类互斥。"
     scopeNote := "不推断实际退费、处分种类或部门间管辖顺序。"
     supporting := [⟨departments.reading.source, .relatedProvision, "责令退费的机关。"⟩,
       ⟨persons.reading.source, .relatedProvision, "处分对象。"⟩]
     externalFacts := ["收费合规、向受教育者收费、机关职权和人员直接责任。"] },
   fun compliant learner authority person =>
    let trigger := learner.and compliant.not
    (trigger, byRole departments.expected authority trigger, byRole persons.expected person trigger)⟩

theorem fee_roles (c l : FactStatus) (a : Department → FactStatus) (p : Person → FactStatus) :
    let out := feeConsequences.expected c l a p
    (out.1 = .established ↔ l = .established ∧ c = .negated) ∧
    (out.2.1 = .established ↔
      (a .education = .established ↔ a .otherCompetent ≠ .established) ∧ out.1 = .established) ∧
    (out.2.2 = .established ↔
      (p .supervisor = .established ↔ p .otherResponsible ≠ .established) ∧ out.1 = .established) := by
  have hn : c.not = .established ↔ c = .negated := by cases c <;> decide
  dsimp only [feeConsequences, byRole, departments, persons]
  refine ⟨(FactStatus.and_eq_established_iff ..).trans (and_congr_right fun _ => hn), ?_, ?_⟩
  · simp only [List.filter_cons, List.filter_nil]
    cases a .education <;> cases a .otherCompetent <;> simp
  · simp only [List.filter_cons, List.filter_nil]
    cases p .supervisor <;> cases p .otherResponsible <;> simp

theorem disclosure_and_refund (a : Department → FactStatus) (p : Person → FactStatus) :
    feeDuty.expected .negated .established = .negated ∧
    (feeConsequences.expected .negated .established a p).1 = .established ∧
    feeDuty.expected .undetermined .negated = .negated ∧
    (feeConsequences.expected .undetermined .established a p).1 = .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem unverified_roles (c l x y : FactStatus) :
    (feeConsequences.expected c l (fun _ => x) (fun _ => y)).2 =
      (.undetermined, .undetermined) := by
  cases x <;> cases y <;> rfl

/-! ## 受教育者的两种申诉依据与诉讼依据 -/

@[legal_model, legal_non_action] inductive Interest where
  | personal | property | otherLawful
  deriving DecidableEq

@[legal_model] def interests : LegalModel (List Interest) :=
  ⟨{ source := resources.reading.source.atPosition 43 "1.4"
       "对学校、教师侵犯其人身权、财产权等合法权益，提出申诉或者依法提起诉讼；"
     methods := [.literal]
     conclusion := "两类主体任一侵犯所列权益即可。等涵盖其他已核实为合法的权益。"
     scopeNote := "受教育者依此分句申诉或依法起诉的实体事由，不裁断诉讼要件。"
     externalFacts := ["学校和教师各自对受教育者各类权益的侵害，含其他权益的合法性。"] },
   [.personal, .property, .otherLawful]⟩

@[legal_model] def interestTerms : LegalModel.EnumerationMapping interests :=
  { entries := [("人身权", [.personal]), ("财产权", [.property]), ("等合法权益", [.otherLawful])] }

@[legal_model, legal_non_action] inductive Infringer where
  | school | teacher
  deriving DecidableEq

@[legal_model] def infringers : LegalModel (List Infringer) :=
  ⟨interests.reading, [.school, .teacher]⟩

@[legal_model] def infringerTerms : LegalModel.EnumerationMapping infringers :=
  { entries := [("学校", [.school]), ("教师", [.teacher])] }

/-- 先问有无申诉依据，再问本项是否明示可依法起诉的事由。 -/
@[legal_model] def remedies :
    LegalModel (FactStatus → (Interest → FactStatus) → (Interest → FactStatus) →
      FactStatus × FactStatus) :=
  ⟨{ source := resources.reading.source.atPosition 43 "1.4"
       "对学校给予的处分不服向有关部门提出申诉，"
     methods := [.literal, .systematic]
     conclusion := "处分不服可向有关部门申诉。侵权分句另给申诉或依法起诉的选择，两事由可并存。"
     scopeNote := "未命中第二分句不排除其他诉权。未设先行申诉条件。"
     supporting := [⟨interests.reading.source, .relatedProvision, "侵权救济。"⟩,
       ⟨resources.reading.source.atPosition 43 "1" "受教育者享有下列权利：", .relatedProvision, "权利主体。"⟩]
     externalFacts := ["对学校给予的处分不服、学校和教师分别侵害各类权益的事实。"] },
   fun objection school teacher =>
    let claim : Infringer → Interest → FactStatus
      | .school => school
      | .teacher => teacher
    let injury := interests.expected.foldr (fun i rest =>
      (infringers.expected.foldr (fun a acc => (claim a i).or acc) .negated).or rest) .negated
    (objection.or injury, injury)⟩

theorem remedies_iff (d : FactStatus) (s t : Interest → FactStatus) :
    let out := remedies.expected d s t
    (out.1 = .established ↔ d = .established ∨ out.2 = .established) ∧
    (out.2 = .established ↔ ∃ i, s i = .established ∨ t i = .established) := by
  refine ⟨either _ _, ?_⟩
  simp only [remedies, interests, infringers, List.foldr, either, reduceCtorEq, or_false]
  constructor
  · rintro (h | h | h)
    · exact ⟨.personal, h⟩
    · exact ⟨.property, h⟩
    · exact ⟨.otherLawful, h⟩
  · rintro ⟨i,h⟩
    cases i
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)

theorem objection_alone (d : FactStatus) :
    remedies.expected d (fun _ => .negated) (fun _ => .negated) = (d, .negated) ∧
    remedies.expected .established (fun _ => .undetermined) (fun _ => d) =
      (.established, if d = .established then .established else .undetermined) := by
  cases d <;> decide

example : remedies.expected .negated (fun _ => .negated)
    (fun | .otherLawful => .established | _ => .negated) = (.established, .established) := by
  decide

/-! ## 各级人民政府的三个增长 -/

@[legal_model, legal_non_action] inductive Indicator where
  | perStudent | teacherPay | publicPerStudent
  deriving DecidableEq

@[legal_model] def indicators : LegalModel (List Indicator) :=
  ⟨{ source := resources.reading.source.atPosition 56 "2"
       "并使按在校学生人数平均的教育费用逐步增长，保证教师工资和学生人均公用经费逐步增长。"
     methods := [.literal]
     conclusion := "生均教育费用单列，最后一组的工资和人均公用经费须分别满足逐步增长。"
     scopeNote := "以核定的趋势为输入，不以单年差值替代逐步增长。"
     externalFacts := ["同级同口径下各指标逐步增长的认定。"] },
   [.perStudent, .teacherPay, .publicPerStudent]⟩

@[legal_model] def indicatorTerms : LegalModel.EnumerationMapping indicators :=
  { entries := [("按在校学生人数平均的教育费用", [.perStudent]),
      ("教师工资", [.teacherPay]), ("学生人均公用经费", [.publicPerStudent])] }

/-- 输入同一正分母下拨款和收入增长的整数分子。返回严格比较与全部要求。 -/
@[legal_model] def growth :
    LegalModel (Option (Int × Int) → (Indicator → FactStatus) → FactStatus × FactStatus) :=
  ⟨{ source := resources.reading.source.atPosition 56 "2"
       "各级人民政府教育财政拨款的增长应当高于财政经常性收入的增长，"
     methods := [.literal]
     conclusion := "高于排除相等。比较成立还须满足后两组逐步增长要求。"
     scopeNote := "仅检验可比增长值的大小关系，不认定负增长是否履行投入义务。"
     supporting := [⟨indicators.reading.source, .relatedProvision, "另两组增长要求。"⟩]
     assumptions := ["经核定的可比增长值精确通分，分母为正，不取整。缺值或不可比记为缺证。"]
     externalFacts := ["同级政府、同期间和同口径的两项增长数据及各项趋势。"] },
   fun pair trend =>
    let higher : FactStatus := match pair with
      | none => .undetermined
      | some (grant, income) => .ofBool (decide (income < grant))
    (higher, higher.and (indicators.expected.foldr (fun i rest => (trend i).and rest) .established))⟩

theorem growth_iff (a b : Int) (t : Indicator → FactStatus) :
    (growth.expected (some (a,b)) t).2 = .established ↔
      b < a ∧ t .perStudent = .established ∧ t .teacherPay = .established ∧
      t .publicPerStudent = .established := by
  by_cases h : b < a <;>
    simp [growth, indicators, FactStatus.and_eq_established_iff, h, FactStatus.ofBool]

theorem growth_limits (n : Int) (t : Indicator → FactStatus) :
    (growth.expected (some (n-1,n)) t).1 = .negated ∧
    (growth.expected (some (n,n)) t).1 = .negated ∧
    (growth.expected (some (n+1,n)) t).1 = .established := by
  simp [growth, FactStatus.ofBool,
    show ¬ n < n - 1 by omega, show n < n + 1 by omega]

theorem missing_growth (t : Indicator → FactStatus) :
    (growth.expected none t).1 = .undetermined ∧
    (growth.expected none t).2 ≠ .established := by
  simp [growth, FactStatus.and_eq_established_iff]

theorem missing_comparison_with_trends (t : Indicator → FactStatus) :
    (growth.expected none t).2 = .negated ↔
      t .perStudent = .negated ∨ t .teacherPay = .negated ∨ t .publicPerStudent = .negated := by
  simp only [growth, indicators, List.foldr]
  cases t .perStudent <;> cases t .teacherPay <;> cases t .publicPerStudent <;> decide

theorem pay_independent (n : Int) :
    (growth.expected (some (n+1,n))
      (fun | .teacherPay => .negated | _ => .established)).2 = .negated := by
  simp only [growth, indicators, List.foldr, show n < n + 1 by omega, decide_true]
  rfl

-- 条号误移不改变计算值，另核每个主引和辅引的条款项位置。
example :
    let readings := [profitBan.reading, basics.reading, feeDuty.reading,
      feeConsequences.reading, remedies.reading, growth.reading]
    readings.map (fun r => (r.source :: r.supporting.map (·.source)).map
        (fun s => (s.provision.article, s.provision.paragraph))) =
      [[(26, "4")], [(27, "1"), (27, "1.1"), (27, "1.2"), (27, "1.3"), (27, "1.4")],
       [(30, "1.5"), (30, "1")], [(78, "1"), (78, "1"), (78, "1")],
       [(43, "1.4"), (43, "1.4"), (43, "1")], [(56, "2"), (56, "2")]] := by
  decide

end CnLaw.Semantics.Education.Duties
