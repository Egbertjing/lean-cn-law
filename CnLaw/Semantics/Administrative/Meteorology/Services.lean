import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国气象法》迁站、探测环境、预报发布与灾害防御
2016-11-07 第三次修正并施行。第12、20、21、22、30、31、37条选段。
https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202307/t20230714_3162873.html

每次查同一迁站申请、工程、发布行为、作业或装置。三值只回答各段所问的条件。
第12条另与《气象设施和气象探测环境保护条例》第18条第3款并列，未裁断效力。
https://xzfg.moj.gov.cn/front/law/detail?LawID=353
-/

namespace CnLaw.Semantics.Meteorology.Services
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取的肯定条件"]
private theorem either_yes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定的肯定条件"]
private theorem contrary_yes (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 迁站。两种文本分别问是否由国务院气象主管机构审批。 -/

/-- 否定表示省级审批。未核定确需迁移的法定事由时不分派机关。 -/
@[legal_model] def statutoryCentral :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_037", "2016-11-07", 12, "1"⟩,
       "未经依法批准，任何组织或者个人不得迁移气象台站；确因实施城市规划或者国家重点工程建设，需要迁移国家基准气候站、基本气象站的，应当报经国务院气象主管机构批准；需要迁移其他气象台站的，应当报经省、自治区、直辖市气象主管机构批准。"⟩
     methods := [.literal]
     conclusion := "确因所列事由需要迁站时，以两类明列站与其他站区分国务院和省级气象主管机构审批。"
     scopeNote := "只判断所列事由下的审批层级。事由不明或均不成立仍不得擅迁，不推断其他事由能否获批。"
     externalFacts := ["实施城市规划、国家重点工程建设各自是否确需迁站，国家基准气候站、基本气象站身份。"] },
   fun planning project reference basic =>
     if planning.or project = .established then reference.or basic else .undetermined⟩

theorem central_iff (p k r b : FactStatus) :
    statutoryCentral.expected p k r b = .established ↔
      (p = .established ∨ k = .established) ∧ (r = .established ∨ b = .established) := by
  by_cases h : p.or k = .established <;> simp [statutoryCentral, ← either_yes, h]

theorem provincial_iff (p k r b : FactStatus) :
    statutoryCentral.expected p k r b = .negated ↔
      (p = .established ∨ k = .established) ∧ r = .negated ∧ b = .negated := by
  by_cases h : p.or k = .established <;>
    simp [statutoryCentral, ← either_yes, ← FactStatus.or_eq_negated_iff, h]

/-- 在两文本共同适用的国家重点工程场景比较，额外核实大气本底站身份。 -/
@[legal_model] def regulationCentral :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "moj_353" "气象设施和气象探测环境保护条例", "2016-02-06", 18, "3"⟩,
       "申请迁移大气本底站、国家基准气候站、国家基本气象站的，由受理申请的省、自治区、直辖市气象主管机构签署意见并报送国务院气象主管机构审批；申请迁移其他气象台站的，由省、自治区、直辖市气象主管机构审批，并报送国务院气象主管机构备案。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨statutoryCentral.reading.source, .relatedProvision, "与法律明列站类比较审批机关。"⟩]
     conclusion := "三类站报国务院气象主管机构审批，其他站由省级审批。签署意见和备案均不算审批。"
     scopeNote := "比较以国家重点工程确需迁站的申请为例，不判断新址或申请手续。"
     assumptions := ["比较时基本气象站按国家基本气象站对齐，不假定本底站必然兼属或不兼属前两类。"]
     externalFacts := ["国家基准气候站、国家基本气象站、大气本底站身份。"] },
   fun reference basic background => (reference.or basic).or background⟩

/-- 待复核。恰在本底站且另两项身份均否时，法律按余类分派与条例明列分派相反。 -/
theorem background_difference_iff (p r b a : FactStatus) :
    (statutoryCentral.expected p .established r b = .negated ∧
      regulationCentral.expected r b a = .established) ↔
      r = .negated ∧ b = .negated ∧ a = .established := by
  rw [provincial_iff]
  simp only [regulationCentral, either_yes]
  grind

theorem uncertain_background (p : FactStatus) :
    statutoryCentral.expected p .established .negated .negated = .negated ∧
      regulationCentral.expected .negated .negated .undetermined = .undetermined := by
  cases p <;> decide

/-! ## 探测环境。禁令与工程开工前提分开检查。 -/

@[legal_model] def radiationBan : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_037", "2016-11-07", 20, "1.2"⟩,
       "（二）在气象探测环境保护范围内设置影响气象探测设施工作效能的高频电磁辐射装置；"⟩
     supporting := [⟨⟨⟨.registered "cn_04_037", "2016-11-07", 20, "1"⟩,
       "禁止下列危害气象探测环境的行为："⟩, .relatedProvision, "统领句规定禁止效果。"⟩]
     methods := [.literal]
     conclusion := "地点、装置设置及效能影响共同构成本项禁令的适用条件。"
     scopeNote := "不自行划定保护距离，也不据本项排除其他禁令。"
     externalFacts := ["是否在保护范围内、是否设置高频电磁辐射装置、是否影响探测设施工作效能。"] },
   fun inside installed affects => inside.and (installed.and affects)⟩

theorem radiation_iff (i s a : FactStatus) :
    radiationBan.expected i s a = .established ↔
      i = .established ∧ s = .established ∧ a = .established := by
  simp only [radiationBan, FactStatus.and_eq_established_iff]

/-- 对新建、扩建、改建中将造成危害的工程，分别查建设单位的事前手续和例外条件。 -/
@[legal_model] def construction :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_037", "2016-11-07", 21, "1"⟩,
       "新建、扩建、改建建设工程，应当避免危害气象探测环境；确实无法避免的，建设单位应当事先征得省、自治区、直辖市气象主管机构的同意，并采取相应的措施后，方可建设。"⟩
     methods := [.literal]
     conclusion := "确实无法避免危害时，开工前须已有省级气象主管机构同意且已采取相应措施。"
     scopeNote := "只查例外所需条件，不以此解除第20条禁令，不判总体开工许可。"
     externalFacts := ["危害确实无法避免、开工前已获同意、开工前措施已落实。"] },
   fun unavoidable priorConsent priorMeasures =>
     let steps := priorConsent.and priorMeasures
     (steps, unavoidable.and steps)⟩

theorem construction_iff (u c m : FactStatus) :
    (construction.expected u c m).2 = .established ↔
      u = .established ∧ c = .established ∧ m = .established := by
  simp only [construction, FactStatus.and_eq_established_iff]

theorem consent_alone_insufficient (u : FactStatus) :
    construction.expected u .established .negated = (.negated, .negated) := by
  cases u <;> decide

example : construction.expected .undetermined .established .established =
    (.established, .undetermined) ∧
    radiationBan.expected .undetermined .established .established = .undetermined := by decide

/-! ## 统一发布与本系统专项预报。每次查一项内容，媒体转播另查。 -/

@[legal_model, legal_non_action] inductive Bulletin where
  /-- 公众气象预报。 -/
  | forecast
  /-- 灾害性天气警报。 -/
  | warning
  deriving DecidableEq, Repr

@[legal_model] def unified : LegalModel (List Bulletin) :=
  ⟨{ source := ⟨⟨.registered "cn_04_037", "2016-11-07", 22, "1"⟩,
       "国家对公众气象预报和灾害性天气警报实行统一发布制度。"⟩
     methods := [.literal]
     conclusion := "两类信息各自适用统一发布制度。"
     scopeNote := "不把所有专项预报一并纳入。" }, [.forecast, .warning]⟩

@[legal_model] def bulletinTerms : LegalModel.EnumerationMapping unified where
  entries := [("公众气象预报", [.forecast]), ("灾害性天气警报", [.warning])]

/-- 针对拟向社会发布的某一类信息。第一项为职责内发布义务，第二项为其他主体发布禁令。
职责指该所属台站对此类信息的具体发布职责。 -/
@[legal_model] def publicIssue :
    LegalModel (Bulletin → FactStatus → (Bulletin → FactStatus) → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_037", "2016-11-07", 22, "2"⟩,
       "各级气象主管机构所属的气象台站应当按照职责向社会发布公众气象预报和灾害性天气警报，并根据天气变化情况及时补充或者订正。其他任何组织或者个人不得向社会发布公众气象预报和灾害性天气警报。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨unified.reading.source, .relatedProvision, "确定统一发布的对象。"⟩]
     conclusion := "所属台站按职责发布，其他主体受禁止。所属台站无该职责时不据此判断越权发布后果。"
     scopeNote := "仅查向社会自行发布。隶属不明或非所属台站却报有该台站职责，两项均待核。不查补充订正。"
     externalFacts := ["信息类别、气象主管机构所属台站身份、该项职责。"] },
   fun item station duty =>
     if item ∈ unified.expected then
       match station, duty item with
       | .established, d => (d, .negated)
       | .negated, .established => (.undetermined, .undetermined)
       | .negated, _ => (.negated, .established)
       | .undetermined, _ => (.undetermined, .undetermined)
     else (.undetermined, .undetermined)⟩

theorem duty_iff (i : Bulletin) (s : FactStatus) (d : Bulletin → FactStatus) :
    (publicIssue.expected i s d).1 = .established ↔
      s = .established ∧ d i = .established := by
  simp only [publicIssue]
  generalize d i = v
  cases i <;> cases s <;> cases v <;> decide

theorem ban_iff (i : Bulletin) (s : FactStatus) (d : Bulletin → FactStatus) :
    (publicIssue.expected i s d).2 = .established ↔
      s = .negated ∧ d i ≠ .established := by
  simp only [publicIssue]
  generalize d i = v
  cases i <;> cases s <;> cases v <;> decide

theorem conflicting_duty (i : Bulletin) :
    publicIssue.expected i .negated (fun _ => .established) = (.undetermined, .undetermined) := by
  cases i <;> decide

/-- 对同一部门台站，核对本款专项发布授权。非列明主体不据此作权限判断。 -/
@[legal_model] def specialist :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_037", "2016-11-07", 22, "3"⟩,
       "国务院其他有关部门和省、自治区、直辖市人民政府其他有关部门所属的气象台站，可以发布供本系统使用的专项气象预报。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨publicIssue.reading.source, .relatedProvision, "另查面向社会的发布禁令。"⟩]
     conclusion := "两类其他有关部门的所属台站均须同时满足专项内容和本系统用途，才有本款授权。"
     scopeNote := "不把内部专项授权扩张为向社会发布公众预报或警报的权限。"
     externalFacts := ["国务院或省级政府其他有关部门所属气象台站身份分别取证，专项性质、本系统用途。"] },
   fun national provincial specific ownSystem =>
     if national.or provincial = .established then specific.and ownSystem else .undetermined⟩

theorem specialist_iff (n p s o : FactStatus) :
    specialist.expected n p s o = .established ↔
      (n = .established ∨ p = .established) ∧ s = .established ∧ o = .established := by
  by_cases h : n.or p = .established <;>
    simp [specialist, ← either_yes, h, FactStatus.and_eq_established_iff]

/-- 同一其他部门台站的两次发布。内部专项获准，改向社会发布两类统一信息仍受禁令。 -/
theorem separate_audiences (i : Bulletin) (n p : FactStatus)
    (h : n = .established ∨ p = .established) :
    specialist.expected n p .established .established = .established ∧
      specialist.expected n p .established .negated = .negated ∧
      (publicIssue.expected i .negated (fun _ => .negated)).2 = .established := by
  rw [← either_yes] at h
  cases i <;> simp [specialist, h] <;> decide

/-! ## 人工影响天气作业与防雷。只判条件，不代替个案处理。 -/

/-- 三项要求适用于实施作业的组织。 -/
@[legal_model] def operation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_037", "2016-11-07", 30, "3"⟩,
       "实施人工影响天气作业的组织必须具备省、自治区、直辖市气象主管机构规定的条件，并使用符合国务院气象主管机构要求的技术标准的作业设备，遵守作业规范。"⟩
     methods := [.literal]
     conclusion := "组织条件、实际使用的设备标准和作业规范缺一不可。"
     scopeNote := "不另设资格证要求。未确认实施作业的组织身份不评价履行。"
     externalFacts := ["实施组织身份、省级规定条件、所用设备符合国家主管机构要求的技术标准、遵守作业规范。"] },
   fun operator qualified equipment procedure =>
     if operator = .established then qualified.and (equipment.and procedure) else .undetermined⟩

theorem operation_iff (o q e p : FactStatus) :
    operation.expected o q e p = .established ↔
      o = .established ∧ q = .established ∧ e = .established ∧ p = .established := by
  by_cases h : o = .established <;> simp [operation, h, FactStatus.and_eq_established_iff]

theorem outside_operation (o q e p : FactStatus) (h : o ≠ .established) :
    operation.expected o q e p = .undetermined := by simp [operation, h]

example : operation.expected .established .established .established .negated = .negated ∧
    operation.expected .established .established .established .undetermined = .undetermined := by decide

/-- 检查安装时的义务违反。符合性按国务院气象主管机构规定的使用要求核实。 -/
@[legal_model] def installation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_037", "2016-11-07", 31, "2"⟩,
       "安装的雷电灾害防护装置应当符合国务院气象主管机构规定的使用要求。"⟩
     methods := [.literal]
     conclusion := "已安装而装置不符合使用要求，违反本款。"
     scopeNote := "仅查安装事实与装置符合性，不判哪些设施必须安装。"
     externalFacts := ["安装行为、安装时装置是否符合使用要求。"] },
   fun installed meets => installed.and meets.not⟩

theorem installation_iff (i m : FactStatus) :
    installation.expected i m = .established ↔ i = .established ∧ m = .negated := by
  simp only [installation, FactStatus.and_eq_established_iff, contrary_yes]

/-- 分别核查安装行为的改正警告条件、使用行为的赔偿条件。使用者可能不同于安装者。 -/
@[legal_model] def lightning :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_037", "2016-11-07", 37, "1"⟩,
       "违反本法规定，安装不符合使用要求的雷电灾害防护装置的，由有关气象主管机构责令改正，给予警告。使用不符合使用要求的雷电灾害防护装置给他人造成损失的，依法承担赔偿责任。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨installation.reading.source, .relatedProvision, "安装时装置须符合使用要求。"⟩]
     conclusion := "安装不合要求触发改正警告条件。使用时另查不符合要求及使用给他人造成损失。"
     scopeNote := "分别查两行为，使用被否定却认定使用致损时赔偿条件待核。不裁判个案责任或数额。"
     externalFacts := ["安装及当时符合性、使用及当时符合性、该使用导致他人损失。"] },
   fun installed atInstall used atUse causedLoss =>
     (installation.expected installed atInstall,
      if used = .negated ∧ causedLoss = .established then .undetermined
      else used.and (atUse.not.and causedLoss))⟩

theorem lightning_iff (i m u t l : FactStatus) :
    ((lightning.expected i m u t l).1 = .established ↔ i = .established ∧ m = .negated) ∧
    ((lightning.expected i m u t l).2 = .established ↔
      u = .established ∧ t = .negated ∧ l = .established) := by
  refine ⟨installation_iff i m, ?_⟩
  change (if u = .negated ∧ l = .established then FactStatus.undetermined
    else u.and (t.not.and l)) = _ ↔ _
  cases u <;> cases t <;> cases l <;> decide

theorem no_loss (u t : FactStatus) :
    lightning.expected .established .negated u t .negated = (.established, .negated) := by
  cases u <;> cases t <;> decide

theorem contradictory_loss (i m t : FactStatus) :
    (lightning.expected i m .negated t .established).2 = .undetermined := by rfl

example : lightning.expected .established .established .established .negated .established =
    (.negated, .established) := by decide

-- 条号变异不会改变三值计算。另核主法源顺序、统领句及项号，防止证明指向相邻条文。
example :
    [statutoryCentral.reading.source, regulationCentral.reading.source,
      radiationBan.reading.source, construction.reading.source, unified.reading.source,
      publicIssue.reading.source, specialist.reading.source, operation.reading.source,
      installation.reading.source, lightning.reading.source].map
        (fun s => (s.provision.article, s.provision.paragraph)) =
      [(12, "1"), (18, "3"), (20, "1.2"), (21, "1"), (22, "1"), (22, "2"),
       (22, "3"), (30, "3"), (31, "2"), (37, "1")] ∧
    radiationBan.reading.supporting.map (fun s => s.source.provision.article) = [20] := by decide

end CnLaw.Semantics.Meteorology.Services
