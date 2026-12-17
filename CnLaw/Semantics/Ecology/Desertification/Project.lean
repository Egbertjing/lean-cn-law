import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国防沙治沙法》治理项目的准备与权益
2018-10-26 修正施行文本。2026-11-06 修改决定未涉及下列条文。
https://www.mee.gov.cn/ywgz/fgbz/fl/201811/t20181114_673626.shtml
第10、24、25条区分规划、公益服务与权利人义务。第26、27条联核申请与方案。
第34、35条分查年限上限和划区补偿。每次核同一地块、项目和相应主体。
-/
namespace CnLaw.Semantics.Desertification.Project
open CnLaw CnLaw.Organization

@[legal_model] def planning : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_012", "2018-10-26", 10, "1"⟩,
       "从事防沙治沙活动，以及在沙化土地范围内从事开发利用活动，必须遵循防沙治沙规划。"⟩
     methods := [.literal]
     conclusion := "防沙治沙活动直接受规划约束。另一类开发利用活动须核所在区域。"
     scopeNote := "只判遵循规划的义务是否触发，不判断规划效力。"
     externalFacts := ["从事防沙治沙、从事开发利用、地点在沙化土地范围内。"] },
   fun control development inside => control.or (development.and inside)⟩

theorem planning_iff (c d i : FactStatus) :
    planning.expected c d i = .established ↔
      c = .established ∨ d = .established ∧ i = .established := by
  cases c <;> cases d <;> cases i <;> decide

/-- 逐项核对主管部门提供的两项服务。 -/
@[legal_model, legal_non_action] inductive Service where
  | site | freeGuidance
  deriving DecidableEq, Repr

@[legal_model] def services : LegalModel (List Service) :=
  ⟨{ source := ⟨⟨.registered "cn_07_012", "2018-10-26", 24, "2"⟩,
       "治理地点和无偿技术指导"⟩
     methods := [.literal]
     conclusion := "地点与无偿指导并列，不能互相替代。"
     scopeNote := "限公益性治沙服务。"
     externalFacts := ["指导是否无偿。"] }, [.site, .freeGuidance]⟩

@[legal_model] def serviceMap : LegalModel.EnumerationMapping services where
  entries := [("治理地点", [.site]), ("无偿技术指导", [.freeGuidance])]

@[legal_model] def support : LegalModel (FactStatus → FactStatus → (Service → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_012", "2018-10-26", 24, "2"⟩,
       "县级以上地方人民政府林业草原或者其他有关行政主管部门，应当为公益性治沙活动提供治理地点和无偿技术指导。"⟩
     methods := [.literal]
     conclusion := "就公益项目核查适格部门是否齐备提供两项服务。"
     scopeNote := "主体或项目不在本款范围时不评价履行。"
     externalFacts := ["公益性质、部门层级与职责、各项实际提供情况。"] },
   fun publicBenefit competent provided =>
     if publicBenefit.and competent = .established then
       FactStatus.all (services.expected.map provided)
     else .undetermined⟩

theorem support_iff (p c : FactStatus) (f : Service → FactStatus) :
    support.expected p c f = .established ↔
      (p = .established ∧ c = .established) ∧
      f .site = .established ∧ f .freeGuidance = .established := by
  by_cases h : p = .established ∧ c = .established <;>
    simp [h, support, services, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 顺次输出治理义务、委托或合作的明示许可、签订并明确权利义务的协议义务。
两个权利人输入均包含相应土地已经沙化的事实。 -/
@[legal_model] def holder :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_012", "2018-10-26", 25, "1"⟩,
       "使用已经沙化的国有土地的使用权人和农民集体所有土地的承包经营权人，必须采取治理措施，改善土地质量；确实无能力完成治理任务的，可以委托他人治理或者与他人合作治理。委托或者合作治理的，应当签订协议，明确各方的权利和义务。"⟩
     methods := [.literal]
     conclusion := "确实无能力才有此处明示许可，治理义务仍在。实际委托或合作即另核协议义务。"
     scopeNote := "不从许可未证推出禁止。两种相斥的权属同时成立或主体不明时不作判断。"
     externalFacts := ["国有地使用权人、农民集体地承包经营权人、确实无能力、实际委托、实际合作。"] },
   fun state collective unable entrusted joint =>
     if (state.or collective = .established ∧ state.and collective ≠ .established) then
       (.established, unable, entrusted.or joint)
     else (.undetermined, .undetermined, .undetermined)⟩

theorem holder_scope (s c u e j : FactStatus) :
    (holder.expected s c u e j).1 = .established ↔
      (s = .established ∨ c = .established) ∧ ¬(s = .established ∧ c = .established) := by
  have either : s.or c = .established ↔ s = .established ∨ c = .established := by
    cases s <;> cases c <;> decide
  simp only [holder, ne_eq, either, FactStatus.and_eq_established_iff]
  split <;> simp_all

theorem agreement_independent (s c u e j : FactStatus)
    (h : (holder.expected s c u e j).1 = .established) :
    (holder.expected s c u e j).2.1 = u ∧
    ((holder.expected s c u e j).2.2 = .established ↔ e = .established ∨ j = .established) := by
  simp only [holder] at h ⊢
  split at h <;> simp_all
  cases e <;> cases j <;> decide

example : holder.expected .established .negated .undetermined .negated .established =
    (.established, .undetermined, .established) := by decide

/-- 起初既无所有权也无使用权时，核查先签约并依法取得使用权的义务。
申请时仍须另核附件，不以起初已有权利替代治理协议。 -/
@[legal_model] def priorDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_012", "2018-10-26", 26, "1"⟩,
       "不具有土地所有权或者使用权的单位和个人从事营利性治沙活动的，应当先与土地所有权人或者使用权人签订协议，依法取得土地使用权。"⟩
     methods := [.literal]
     conclusion := "将不具有理解为否定两种权利的析取，核查营利项目先签约取得使用权的义务。"
     scopeNote := "只判本款特别义务的触发，不判断取得效力或签约履行。"
     externalFacts := ["营利性、原有所有权、原有使用权。"] },
   fun profit owns uses => if profit = .established then (owns.or uses).not else .undetermined⟩

example : holder.expected .established .established .established .established .negated =
    (.undetermined, .undetermined, .undetermined) := by decide

theorem prior_duty_iff (p o u : FactStatus) :
    priorDuty.expected p o u = .established ↔
      p = .established ∧ o = .negated ∧ u = .negated := by
  cases p <;> cases o <;> cases u <;> decide

@[legal_model, legal_non_action] inductive Content where
  | boundary | schedule | measures | water | aftercare | other
  deriving DecidableEq, Repr

@[legal_model] def contents : LegalModel (List Content) :=
  ⟨{ source := ⟨⟨.registered "cn_07_012", "2018-10-26", 27, "1"⟩,
       "本法第二十六条第二款第二项所称治理方案，应当包括以下内容："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_07_012", "2018-10-26", 27, "1.1"⟩,
       "（一）治理范围界限；"⟩, .relatedProvision, "核对治理范围界限。"⟩,
       ⟨⟨⟨.registered "cn_07_012", "2018-10-26", 27, "1.2"⟩,
       "（二）分阶段治理目标和治理期限；"⟩, .relatedProvision, "核对分阶段治理目标和治理期限。"⟩,
       ⟨⟨⟨.registered "cn_07_012", "2018-10-26", 27, "1.3"⟩,
       "（三）主要治理措施；"⟩, .relatedProvision, "核对主要治理措施。"⟩,
       ⟨⟨⟨.registered "cn_07_012", "2018-10-26", 27, "1.4"⟩,
       "（四）经当地水行政主管部门同意的用水来源和用水量指标；"⟩, .relatedProvision, "核对经当地水行政主管部门同意的用水来源和用水量指标。"⟩,
       ⟨⟨⟨.registered "cn_07_012", "2018-10-26", 27, "1.5"⟩,
       "（五）治理后的土地用途和植被管护措施；"⟩, .relatedProvision, "核对治理后的土地用途和植被管护措施。"⟩,
       ⟨⟨⟨.registered "cn_07_012", "2018-10-26", 27, "1.6"⟩,
       "（六）其他需要载明的事项。"⟩, .relatedProvision, "核对其他需要载明的事项。"⟩]
     conclusion := "六项均须核查，末项随项目需要确定。"
     scopeNote := "只列方案内容，不裁断材料真实性。"
     externalFacts := ["各项核实情况。"] }, [.boundary, .schedule, .measures, .water, .aftercare, .other]⟩

@[legal_model] def contentsMap : LegalModel.EnumerationMapping contents where
  entries := [("治理范围界限", [.boundary]),
              ("分阶段治理目标和治理期限", [.schedule]),
              ("主要治理措施", [.measures]),
              ("经当地水行政主管部门同意的用水来源和用水量指标", [.water]),
              ("治理后的土地用途和植被管护措施", [.aftercare]),
              ("其他需要载明的事项", [.other])]

/-- 方案内各事项分别取证。otherComplete 含经核实无需另载事项的情形。 -/
@[legal_model] structure Plan where
  boundary : FactStatus
  stagedGoals : FactStatus
  deadline : FactStatus
  measures : FactStatus
  waterSource : FactStatus
  waterQuota : FactStatus
  localWaterConsent : FactStatus
  futureUse : FactStatus
  vegetationCare : FactStatus
  otherComplete : FactStatus

@[legal_model] def complete : LegalModel (Plan → FactStatus) :=
  ⟨{ source := contents.reading.source
     supporting := contents.reading.supporting
     methods := [.literal]
     conclusion := "逐项合取。来源与用水量指标都要载明并取得当地水行政主管部门同意。"
     scopeNote := "只查方案内容，规划相符性另核。"
     externalFacts := ["各项记载、同意覆盖二者、其他应载事项是否齐备。"] },
   fun p => FactStatus.all (contents.expected.map fun
     | .boundary => p.boundary
     | .schedule => p.stagedGoals.and p.deadline
     | .measures => p.measures
     | .water => (p.waterSource.and p.waterQuota).and p.localWaterConsent
     | .aftercare => p.futureUse.and p.vegetationCare
     | .other => p.otherComplete)⟩

theorem content_iff (p : Plan) :
    complete.expected p = .established ↔
      p.boundary = .established ∧ p.stagedGoals = .established ∧ p.deadline = .established ∧
      p.measures = .established ∧ p.waterSource = .established ∧ p.waterQuota = .established ∧
      p.localWaterConsent = .established ∧ p.futureUse = .established ∧
      p.vegetationCare = .established ∧ p.otherComplete = .established := by
  simp [complete, contents, FactStatus.all, FactStatus.and_eq_established_iff, and_assoc]

@[legal_model, legal_non_action] inductive Attachment where
  | titleAndAgreement | plan | funds
  deriving DecidableEq, Repr

@[legal_model] def attachments : LegalModel (List Attachment) :=
  ⟨{ source := ⟨⟨.registered "cn_07_012", "2018-10-26", 26, "2"⟩,
       "在治理活动开始之前，从事营利性治沙活动的单位和个人应当向治理项目所在地的县级以上地方人民政府林业草原行政主管部门或者县级以上地方人民政府指定的其他行政主管部门提出治理申请，并附具下列文件："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_07_012", "2018-10-26", 26, "2.1"⟩,
       "（一）被治理土地权属的合法证明文件和治理协议；"⟩, .relatedProvision, "核对被治理土地权属的合法证明文件和治理协议。"⟩,
       ⟨⟨⟨.registered "cn_07_012", "2018-10-26", 26, "2.2"⟩,
       "（二）符合防沙治沙规划的治理方案；"⟩, .relatedProvision, "核对符合防沙治沙规划的治理方案。"⟩,
       ⟨⟨⟨.registered "cn_07_012", "2018-10-26", 26, "2.3"⟩,
       "（三）治理所需的资金证明。"⟩, .relatedProvision, "核对治理所需的资金证明。"⟩]
     conclusion := "三项均须附具，第一项的权属证明与治理协议均须具备。"
     scopeNote := "只列申请附件，不裁断材料真实性。"
     externalFacts := ["各项核实情况。"] }, [.titleAndAgreement, .plan, .funds]⟩

@[legal_model] def attachmentsMap : LegalModel.EnumerationMapping attachments where
  entries := [("被治理土地权属的合法证明文件和治理协议", [.titleAndAgreement]),
              ("符合防沙治沙规划的治理方案", [.plan]),
              ("治理所需的资金证明", [.funds])]

/-- 同一次申请。两个途径均指实际向项目所在地相应层级的法定机关提出。
方案内容可以事先核查，提出申请时另查该方案是否随附。 -/
@[legal_model] structure Filing where
  beforeStart : FactStatus
  forestry : FactStatus
  designated : FactStatus
  titleProof : FactStatus
  agreement : FactStatus
  attached : FactStatus
  conforms : FactStatus
  plan : Plan
  funds : FactStatus

@[legal_model] def filing : LegalModel (FactStatus → Filing → FactStatus) :=
  ⟨{ source := attachments.reading.source
     methods := [.literal, .systematic]
     supporting := attachments.reading.supporting ++
       [⟨complete.reading.source, .relatedProvision, "治理方案内容按第27条核查。"⟩]
     conclusion := "开始前向两类主管部门之一提出，并附齐文件。随附的方案须符合规划且内容完整。"
     scopeNote := "只评价营利性治沙申请要求，不判受理、批准或处罚。"
     externalFacts := ["营利性、提出时点、受文部门资格及指定、所附文件与方案核查。"] },
   fun profit f =>
     if profit = .established then
       (f.beforeStart.and (f.forestry.or f.designated)).and
         (FactStatus.all (attachments.expected.map fun
           | .titleAndAgreement => f.titleProof.and f.agreement
           | .plan => f.attached.and (f.conforms.and (complete.expected f.plan))
           | .funds => f.funds))
     else .undetermined⟩

theorem filing_iff (p : FactStatus) (f : Filing) :
    filing.expected p f = .established ↔
      p = .established ∧ f.beforeStart = .established ∧
      (f.forestry = .established ∨ f.designated = .established) ∧
      f.titleProof = .established ∧ f.agreement = .established ∧
      f.attached = .established ∧ f.conforms = .established ∧
      complete.expected f.plan = .established ∧ f.funds = .established := by
  have dest : (f.forestry.or f.designated = .established) ↔
      f.forestry = .established ∨ f.designated = .established := by
    cases f.forestry <;> cases f.designated <;> decide
  cases p <;> simp [filing, attachments, FactStatus.all, FactStatus.and_eq_established_iff, dest, and_assoc]

theorem missing_agreement (f : Filing) (h : f.agreement = .negated) :
    filing.expected .established f = .negated := by
  have left (x : FactStatus) : x.and .negated = .negated := by cases x <;> rfl
  have right (x : FactStatus) : FactStatus.and .negated x = .negated := by cases x <;> rfl
  simp [filing, attachments, FactStatus.all, h, left, right]

/-- 已有使用权不触发先行取得义务，仍不能省去申请附件中的治理协议。 -/
theorem existing_right (f : Filing) (h : f.agreement = .negated) :
    priorDuty.expected .established .negated .established = .negated ∧
    filing.expected .established f = .negated :=
  ⟨rfl, missing_agreement f h⟩

theorem outside_profit (p o u : FactStatus) (f : Filing) (h : p ≠ .established) :
    priorDuty.expected p o u = .undetermined ∧ filing.expected p f = .undetermined := by
  simp [priorDuty, filing, h]

/-- 其余条件均满足时，同意未核实与确定未同意产生不同的申请评价。 -/
theorem water_consent (w : FactStatus) :
    let plan : Plan := ⟨.established, .established, .established, .established,
      .established, .established, w, .established, .established, .established⟩
    filing.expected .established ⟨.established, .negated, .established, .established,
      .established, .established, .established, plan, .established⟩ = w := by
  cases w <;> rfl

/-- 已核定的拟定年限以非负有理年表示。只检验上限，不计算起止日期。 -/
@[legal_model] def ceiling :
    LegalModel (FactStatus → FactStatus → Option (Nat × {d : Nat // 0 < d}) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_012", "2018-10-26", 34, "1"⟩,
       "使用已经沙化的国有土地从事治沙活动的，经县级以上人民政府依法批准，可以享有不超过七十年的土地使用权。"⟩
     methods := [.literal]
     conclusion := "在国有沙化土地治沙且依法获批的范围内，不超过包含七十年本数。"
     scopeNote := "只核获批项目的数值上限，零值通过上限不表示获得权利。集体地不适用本测试。"
     assumptions := ["分子与正分母表示精确年数，未知年数不参与比较。"]
     externalFacts := ["使用已沙化国有土地治沙、县级以上人民政府依法批准、拟定年限。"] },
   fun stateProject approval term =>
     if stateProject.and approval = .established then
       match term with
       | none => .undetermined
       | some (n, d) => FactStatus.ofBool (decide (n ≤ 70 * d.val))
     else .undetermined⟩

theorem ceiling_iff (s a : FactStatus) (n : Nat) (d : {d : Nat // 0 < d}) :
    ceiling.expected s a (some (n, d)) = .established ↔
      s = .established ∧ a = .established ∧ n ≤ 70 * d.val := by
  by_cases h : n ≤ 70 * d.val <;> cases s <;> cases a <;> simp [ceiling, h] <;> decide

theorem outside_ceiling (s a : FactStatus) (term : Option (Nat × {d : Nat // 0 < d}))
    (h : ¬(s = .established ∧ a = .established)) :
    ceiling.expected s a term = .undetermined := by
  simp [ceiling, FactStatus.and_eq_established_iff, h]

theorem no_term (s a : FactStatus) :
    ceiling.expected s a none = .undetermined := by simp [ceiling]

theorem year_edges (d : {d : Nat // 0 < d}) :
    let check := fun n => ceiling.expected .established .established (some (n, d))
    check 0 = .established ∧ check 1 = .established ∧
    check (69 * d.val) = .established ∧ check (70 * d.val) = .established ∧
    check (71 * d.val) = .negated ∧ check (70 * d.val + 1) = .negated := by
  have hd := d.property
  have hi : ¬71 * d.val ≤ 70 * d.val := by omega
  have over : ¬70 * d.val + 1 ≤ 70 * d.val := by omega
  simp only [ceiling_iff, true_and]
  exact ⟨by omega, by omega, by omega, by omega, by simp [ceiling, hi]; rfl,
    by simp [ceiling, over]; rfl⟩

@[legal_model, legal_non_action] inductive Zone where
  | natureReserve | closedProtection
  deriving DecidableEq, Repr

@[legal_model] def zones : LegalModel (List Zone) :=
  ⟨{ source := ⟨⟨.registered "cn_07_012", "2018-10-26", 35, "1"⟩,
       "自然保护区或者沙化土地封禁保护区"⟩
     methods := [.literal]
     conclusion := "两类保护区为替代条件。"
     scopeNote := "仅限本条补偿。"
     externalFacts := ["批准划定的保护区类别。"] }, [.natureReserve, .closedProtection]⟩

@[legal_model] def zoneMap : LegalModel.EnumerationMapping zones where
  entries := [("自然保护区", [.natureReserve]), ("沙化土地封禁保护区", [.closedProtection])]

/-- 以批准机关对治理者的义务为对象，分别核实因该特殊要求作出的划区批准。 -/
@[legal_model] def compensation :
    LegalModel (FactStatus → FactStatus → (Zone → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_012", "2018-10-26", 35, "1"⟩,
       "因保护生态的特殊要求，将治理后的土地批准划为自然保护区或者沙化土地封禁保护区的，批准机关应当给予治理者合理的经济补偿。"⟩
     methods := [.literal]
     conclusion := "治理后因保护生态的特殊要求获批划入任一明列区域，批准机关应给予治理者合理经济补偿。"
     scopeNote := "只查义务触发，不计算补偿额，不要求国有地或营利性。"
     externalFacts := ["已治理、划区的特殊生态原因、相应类别的划区批准。"] },
   fun treated special approved =>
     (treated.and special).and ((zones.expected.map approved).foldr FactStatus.or .negated)⟩

theorem compensation_iff (t e : FactStatus) (a : Zone → FactStatus) :
    compensation.expected t e a = .established ↔
      (t = .established ∧ e = .established) ∧
      (a .natureReserve = .established ∨ a .closedProtection = .established) := by
  simp only [compensation, FactStatus.and_eq_established_iff, zones, List.map, List.foldr]
  apply and_congr_right
  intro _
  cases a .natureReserve <;> cases a .closedProtection <;> decide

-- 防止把第26条附件与第27条内容混挂，连同各项的款项路径一起核对。
example :
    [planning.reading.source, services.reading.source, support.reading.source,
     holder.reading.source, priorDuty.reading.source, attachments.reading.source,
     contents.reading.source, ceiling.reading.source, zones.reading.source,
     compensation.reading.source].map (·.provision.article) =
       [10, 24, 24, 25, 26, 26, 27, 34, 35, 35] := by rfl

example :
    (attachments.reading.supporting ++ contents.reading.supporting).map
      (fun x => (x.source.provision.article, x.source.provision.paragraph)) =
    [(26, "2.1"), (26, "2.2"), (26, "2.3"), (27, "1.1"), (27, "1.2"),
     (27, "1.3"), (27, "1.4"), (27, "1.5"), (27, "1.6")] := by rfl

end CnLaw.Semantics.Desertification.Project
