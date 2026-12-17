import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国渔业法》第31至36条 · 从申请船检到持证作业
2025-12-27 修订，2026-05-01 施行。全国目录按施行日定位。
https://www.mee.gov.cn/ywgz/fgbz/fl/202609/t20260908_1165306.shtml

逐环节核对同一申请或同一次作业。未核实或证据冲突的单项事实记为未定。
发证层级、许可条件、证载场所和船检航区各有独立依据，不合成处罚决定。
-/

namespace CnLaw.Semantics.Fisheries.Licensing
open CnLaw CnLaw.Organization

/-- 对已提出的渔业船舶检验申请，检查有无欠缺前置指标的情形。 -/
@[legal_model] def premature :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_004", "2026-05-01"⟩ 31 "3"
        "对应当取得渔业船网工具指标的渔业船舶，单位和个人取得渔业船网工具指标后方可制造、改造并申请检验、登记。"
     methods := [.literal]
     conclusion := "仅在应取得指标且申请检验前尚未取得时，认定违反此次先后顺序。"
     scopeNote := "只核申请检验环节，不判断制造、改造和登记是否合法。"
     externalFacts := ["该船是否须取得指标，申请人是否已在申请前取得。"] },
   fun required prior => required.and prior.not⟩

theorem premature_iff (r p : FactStatus) :
    premature.expected r p = .established ↔ r = .established ∧ p = .negated := by
  cases r <;> cases p <;> decide

/-- 主管部门层级门槛。作为实际等级时取达到的最高档，县级档含县级至省级以下。 -/
@[legal_model, legal_non_action] inductive Tier where
  | county | province | central
  deriving DecidableEq

@[legal_model] def general : LegalModel (List Tier) :=
  ⟨{ source := .inEdition ⟨"cn_07_004", "2026-05-01"⟩ 32 "1"
        "捕捞许可证由县级以上人民政府渔业渔政主管部门批准发放。"
     methods := [.literal]
     conclusion := "一般层级下限包含县级。"
     scopeNote := "只核发证部门层级，具体权限另核。" },
   [.county]⟩

@[legal_model] def generalMapping : LegalModel.EnumerationMapping general where
  entries := [("县级以上人民政府渔业渔政主管部门", [.county])]

@[legal_model] def designated : LegalModel (List Tier) :=
  ⟨{ source := .inEdition ⟨"cn_07_004", "2026-05-01"⟩ 32 "2"
        "到国务院渔业渔政主管部门规定的渔业资源渔场从事捕捞作业的，应当取得省级以上人民政府渔业渔政主管部门批准发放的捕捞许可证。"
     methods := [.literal]
     conclusion := "规定渔场的层级下限提高至省级，包含本级。"
     scopeNote := "渔场是否由国务院渔业渔政主管部门规定须外核。" },
   [.province]⟩

@[legal_model] def designatedMapping : LegalModel.EnumerationMapping designated where
  entries := [("省级以上人民政府渔业渔政主管部门", [.province])]

@[legal_model] def highSeas : LegalModel (List Tier) :=
  ⟨{ source := .inEdition ⟨"cn_07_004", "2026-05-01"⟩ 32 "3"
        "到公海从事捕捞作业的，应当取得国务院渔业渔政主管部门批准发放的捕捞许可证"
     methods := [.literal]
     conclusion := "公海作业须取得国务院渔业渔政主管部门发放的证。"
     scopeNote := "只核许可证，条约和协定遵守情况另查。" },
   [.central]⟩

@[legal_model] def highSeasMapping : LegalModel.EnumerationMapping highSeas where
  entries := [("国务院渔业渔政主管部门", [.central])]

/-- 外层缺值为发证证据不明，内层缺值为确定不达一般要求（含无证）。
两个地域条件可同时输入，各自加严。 -/
@[legal_model] def meets : Tier → Option (Option Tier) → FactStatus
  | _, none => .undetermined
  | _, some none => .negated
  | .county, some (some _) | _, some (some .central) => .established
  | .province, some (some .province) => .established
  | _, _ => .negated

@[legal_model] def issuer :
    LegalModel (Option (Option Tier) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := general.reading.source
     supporting := [⟨designated.reading.source, .relatedProvision, "规定渔场的特别层级。"⟩,
                    ⟨highSeas.reading.source, .relatedProvision, "公海作业的特别层级。"⟩]
     methods := [.literal, .systematic]
     conclusion := "在应持证作业中逐项排查层级不足，特别条件未定时仍可判断确定满足或确定不足。"
     scopeNote := "不从跨界本身推断发证层级或证载场所。"
     externalFacts := ["发证情况、是否在规定渔场、是否在公海。"] },
   fun actual ground ocean =>
     let check := fun (tiers : List Tier) => FactStatus.all (tiers.map (fun t => meets t actual))
     (check general.expected).and
       ((ground.not.or (check designated.expected)).and (ocean.not.or (check highSeas.expected)))⟩

theorem county_limit (g h : FactStatus) :
    issuer.expected (some (some .county)) g h = .established ↔
      g = .negated ∧ h = .negated := by
  cases g <;> cases h <;> decide

theorem special_levels (g h : FactStatus) :
    issuer.expected (some (some .province)) g h = h.not ∧
    issuer.expected (some (some .central)) g h = .established := by
  cases g <;> cases h <;> decide

theorem issuer_evidence (g h : FactStatus) :
    issuer.expected none g h = .undetermined ∧
    issuer.expected (some none) g h = .negated := by
  cases g <;> cases h <;> decide

/-- 另查他国管辖海域的批准要求，不沿用公海许可证作批准证据。 -/
@[legal_model] def foreignBreach : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := general.reading.source.atPosition 32 "4" "到他国管辖海域从事捕捞作业的，应当经国务院渔业渔政主管部门批准"
     methods := [.literal]
     conclusion := "在他国管辖海域作业而未获该部门批准才触发本项违反。"
     scopeNote := "限捕捞作业，条约、协定及有关国家法律另核。"
     externalFacts := ["作业海域归属及国务院渔业渔政主管部门批准情况。"] },
   fun foreignArea approved => foreignArea.and approved.not⟩

theorem foreign_approval_iff (f a : FactStatus) :
    foreignBreach.expected f a = .established ↔ f = .established ∧ a = .negated := by
  cases f <;> cases a <;> decide

/-- 用船作业所需的证书种类。 -/
@[legal_model, legal_non_action] inductive Document where
  | ownership | nationality | inspection
  deriving DecidableEq

@[legal_model] def documents : LegalModel (List Document) :=
  ⟨{ source := .inEdition ⟨"cn_07_004", "2026-05-01"⟩ 33 "1.1"
        "（一）有渔业船舶所有权登记证书、国籍证书和检验证书，不使用船舶从事捕捞作业的除外；"
     methods := [.literal]
     conclusion := "用船须三证齐备。"
     scopeNote := "无船例外仅作用于本项。" },
   [.ownership, .nationality, .inspection]⟩

@[legal_model] def documentsMapping : LegalModel.EnumerationMapping documents where
  entries := [("渔业船舶所有权登记证书", [.ownership]),
              ("国籍证书", [.nationality]),
              ("检验证书", [.inspection])]

/-- 另行核实的技术条件。 -/
@[legal_model, legal_non_action] inductive Standard where
  | gear | method
  deriving DecidableEq

@[legal_model] def standards : LegalModel (List Standard) :=
  ⟨{ source := .inEdition ⟨"cn_07_004", "2026-05-01"⟩ 33 "1.2"
        "（二）渔具、捕捞方法符合有关规定；"
     methods := [.literal]
     conclusion := "渔具与捕捞方法均须合规。"
     scopeNote := "适用标准与实际符合情况另核。" },
   [.gear, .method]⟩

@[legal_model] def standardsMapping : LegalModel.EnumerationMapping standards where
  entries := [("渔具", [.gear]),
              ("捕捞方法", [.method])]

@[legal_model] def eligibility :
    LegalModel (FactStatus → (Document → FactStatus) → (Standard → FactStatus) →
      FactStatus → FactStatus) :=
  ⟨{ source := general.reading.source.atPosition 33 "1" "取得捕捞许可证，应当具备下列条件："
     supporting := [⟨documents.reading.source, .relatedProvision, "第1项及其例外。"⟩,
                    ⟨standards.reading.source, .relatedProvision, "第2项仍适用于无船作业。"⟩,
                    ⟨general.reading.source.atPosition 33 "1.3" "（三）国务院渔业渔政主管部门规定的其他条件。",
                     .relatedProvision, "第3项的其他条件也须核实。"⟩]
     methods := [.literal, .systematic]
     conclusion := "无船只免船证要求，三项必要条件合并核查。"
     scopeNote := "只查应申请者的第1款条件，未通过不推导具体处理程序。"
     externalFacts := ["是否用船，各证是否具备，技术条件和主管部门规定的其他条件是否满足。"] },
   fun boat docs ok other =>
     (boat.not.or (FactStatus.all (documents.expected.map docs))).and
       ((FactStatus.all (standards.expected.map ok)).and other)⟩

theorem vessel_requirements (d : Document → FactStatus) (s : Standard → FactStatus)
    (o : FactStatus) :
    eligibility.expected .established d s o = .established ↔
      (d .ownership = .established ∧ d .nationality = .established ∧
       d .inspection = .established) ∧
      (s .gear = .established ∧ s .method = .established) ∧ o = .established := by
  have h (x : FactStatus) : FactStatus.negated.or x = x := by cases x <;> rfl
  simp [eligibility, documents, standards, FactStatus.not, h,
    FactStatus.all, FactStatus.and_eq_established_iff, and_assoc]

theorem boatless_requirements (d : Document → FactStatus) (s : Standard → FactStatus)
    (o : FactStatus) :
    eligibility.expected .negated d s o = .established ↔
      s .gear = .established ∧ s .method = .established ∧ o = .established := by
  simp [eligibility, standards, FactStatus.not, FactStatus.or,
    FactStatus.all, FactStatus.and_eq_established_iff, and_assoc]

theorem missing_document (boat : FactStatus) (d : Document → FactStatus)
    (h : d .inspection = .negated) :
    eligibility.expected boat d (fun _ => .established) .established = boat.not := by
  simp [eligibility, documents, standards, h, FactStatus.all]
  cases boat <;> cases d .ownership <;> cases d .nationality <;> rfl

example : eligibility.expected .negated (fun _ => .negated)
    (fun _ => .established) .undetermined = .undetermined := by decide

/-- 对地方主管部门拟发的证，另核与上级指标的适应性。 -/
@[legal_model] def localCheck :
    LegalModel (FactStatus → (Document → FactStatus) → (Standard → FactStatus) →
      FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := general.reading.source.atPosition 33 "2" "县级以上地方人民政府渔业渔政主管部门批准发放的捕捞许可证，应当与上级人民政府渔业渔政主管部门下达的捕捞限额指标相适应。"
     supporting := [⟨eligibility.reading.source, .relatedProvision, "申请条件继续适用。"⟩]
     methods := [.systematic]
     conclusion := "地方发证须同时核对申请条件和上级捕捞限额指标。"
     scopeNote := "限县级以上地方渔业渔政主管部门，不替代发证权限审查。"
     externalFacts := ["第1款各事实及与上级下达指标的适应性，未核实不得推定相适应。"] },
   fun b d s o fit => (eligibility.expected b d s o).and fit⟩

theorem local_quota (b o q : FactStatus) (d : Document → FactStatus)
    (s : Standard → FactStatus) :
    localCheck.expected b d s o q = .established ↔
      eligibility.expected b d s o = .established ∧ q = .established :=
  FactStatus.and_eq_established_iff _ _

/-- 许可证约束的事项。末项汇总该证其他适用要求。 -/
@[legal_model, legal_non_action] inductive Term where
  | kind | place | period | gearCount | quota | other
  deriving DecidableEq

@[legal_model] def terms : LegalModel (List Term) :=
  ⟨{ source := .inEdition ⟨"cn_07_004", "2026-05-01"⟩ 34 "1"
        "从事捕捞作业的单位和个人，应当按照捕捞许可证规定的作业类型、场所、时限、渔具数量和捕捞限额等进行作业。"
     methods := [.literal]
     conclusion := "前五项分别核对，等指向该许可证还有的其他作业要求。"
     scopeNote := "不从等字单独创设限制。" },
   [.kind, .place, .period, .gearCount, .quota, .other]⟩

@[legal_model] def termsMapping : LegalModel.EnumerationMapping terms where
  entries := [("作业类型", [.kind]),
              ("场所", [.place]),
              ("时限", [.period]),
              ("渔具数量", [.gearCount]),
              ("捕捞限额", [.quota]),
              ("等", [.other])]

@[legal_model] def compliance : LegalModel ((Term → FactStatus) → FactStatus) :=
  ⟨{ source := terms.reading.source
     methods := [.literal]
     conclusion := "逐项符合才通过本款检查，任一违反即可否定。"
     scopeNote := "只查持证捕捞，证载范围不明时对应项待定。"
     externalFacts := ["该次作业与证载条件的符合情况，确认没有其他适用要求时末项满足。"] },
   fun ok => FactStatus.all (terms.expected.map ok)⟩

theorem compliance_iff (ok : Term → FactStatus) :
    compliance.expected ok = .established ↔ ∀ t, ok t = .established := by
  simp only [compliance, FactStatus.all_eq_established_iff, List.mem_map]
  constructor
  · intro h t
    apply h
    exact ⟨t, by cases t <;> decide, rfl⟩
  · rintro h _ ⟨t, _, rfl⟩
    exact h t

theorem outside_place (ok : Term → FactStatus) (h : ok .place = .negated) :
    compliance.expected ok = .negated := by
  simp [compliance, terms, FactStatus.all, h]
  cases ok .kind <;> rfl

/-- 对渔业船舶的一次航行或作业，超出船检航区是独立问题。 -/
@[legal_model] def zoneBreach : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := general.reading.source.atPosition 35 "2" "渔业船舶不得超越船舶检验证书核定的航区航行和作业。"
     methods := [.literal]
     conclusion := "航行或作业任一超出核定航区均触及禁令。"
     scopeNote := "限有可核对航区的渔业船舶，不以发证层级或捕捞场所替代航区。"
     externalFacts := ["航行是否越区、作业是否越区。未经查明的航区不能按未越区处理。"] },
   fun sailing working => sailing.or working⟩

theorem zone_iff (s w : FactStatus) :
    zoneBreach.expected s w = .established ↔ s = .established ∨ w = .established := by
  cases s <;> cases w <;> decide

/-- 即使发证层级达到最高要求，仍能分别出现两种越界。 -/
theorem separate_limits (g h : FactStatus) :
    issuer.expected (some (some .central)) g h = .established ∧
    (compliance.expected (fun t => if t = .place then .negated else .established) = .negated ∧
      zoneBreach.expected .negated .negated = .negated) ∧
    (compliance.expected (fun _ => .established) = .established ∧
      zoneBreach.expected .negated .established = .established) := by
  exact ⟨(special_levels g h).2, by decide⟩

/-- 依船舶来源或变动区分本次检验的适用情形，可同时符合多项。 -/
@[legal_model, legal_non_action] inductive VesselCase where
  | built | modified | purchased | imported
  deriving DecidableEq

@[legal_model] def vessels : LegalModel (List VesselCase) :=
  ⟨{ source := .inEdition ⟨"cn_07_004", "2026-05-01"⟩ 36 "1"
        "制造、改造、购置、进口的渔业船舶应当经船舶检验机构检验合格后，方可下水、作业。"
     methods := [.literal]
     conclusion := "四类船舶均须先经船舶检验机构检验合格。"
     scopeNote := "核对本次下水或作业前的检验，另一次事件须重新取证。" },
   [.built, .modified, .purchased, .imported]⟩

@[legal_model] def vesselsMapping : LegalModel.EnumerationMapping vessels where
  entries := [("制造", [.built]),
              ("改造", [.modified]),
              ("购置", [.purchased]),
              ("进口", [.imported])]

/-- 对一次已发生的下水或作业，未能确认属于本条范围时不作合法性推断。 -/
@[legal_model] def inspectionBreach :
    LegalModel ((VesselCase → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := vessels.reading.source
     methods := [.literal]
     conclusion := "命中任一种情形时，事后才合格不能补足行为当时的前提。"
     scopeNote := "仅核第36条检验顺序，未命中时不评价。"
     externalFacts := ["各类船舶事实，本次行为发生前是否已经船舶检验机构检验合格。"] },
   fun facts prior =>
     if (vessels.expected.map facts).contains .established then prior.not else .undetermined⟩

theorem inspection_iff (f : VesselCase → FactStatus) (p : FactStatus) :
    inspectionBreach.expected f p = .established ↔
      (f .built = .established ∨ f .modified = .established ∨
       f .purchased = .established ∨ f .imported = .established) ∧ p = .negated := by
  simp [inspectionBreach, vessels, eq_comm (a := FactStatus.established)]
  split <;> cases p <;> simp_all [FactStatus.not]

theorem inspection_scope (f : VesselCase → FactStatus) (p : FactStatus)
    (h : ∀ k, f k ≠ .established) :
    inspectionBreach.expected f p = .undetermined := by
  simp [inspectionBreach, vessels, eq_comm (a := FactStatus.established), h]

/-- 对须取得指标的新造船，按时取得指标不能替代下水前的检验合格。 -/
theorem separate_steps (f : VesselCase → FactStatus) (h : f .built = .established)
    (p : FactStatus) :
    premature.expected .established .established = .negated ∧
    inspectionBreach.expected f p = .established ↔ p = .negated := by
  rw [inspection_iff]
  simp [h, premature, FactStatus.not, FactStatus.and]

/- 对照逐条正文的定位回归。条号改变不会改变计算结果，须单独核对，尤其是第33条各项。 -/
example :
    let refs := [premature.reading.source, general.reading.source, designated.reading.source,
      highSeas.reading.source, foreignBreach.reading.source, eligibility.reading.source] ++
      eligibility.reading.supporting.map (fun x => x.source) ++
      [localCheck.reading.source, terms.reading.source, zoneBreach.reading.source,
       vessels.reading.source]
    refs.map (fun x => (x.provision.article, x.provision.paragraph)) =
      [(31, "3"), (32, "1"), (32, "2"), (32, "3"), (32, "4"), (33, "1"),
       (33, "1.1"), (33, "1.2"), (33, "1.3"), (33, "2"), (34, "1"), (35, "2"),
       (36, "1")] := by decide

end CnLaw.Semantics.Fisheries.Licensing
