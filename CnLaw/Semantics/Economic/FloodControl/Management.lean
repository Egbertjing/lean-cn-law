import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-!
# 《中华人民共和国防洪法》建设限制与蓄滞洪区义务
1998-01-01 施行，采用 2016-07-02 第三次修正本。
https://www.shpt.gov.cn/zhengwu/flfg-yjjzcwj/2024/104/112838/0d419c4e838b4395bc574be2293d2cd8.pdf

第16、22、23条先核用地和行为，第27、33条区分办理手续与实际开工，
第32条另核居民外迁与直接受益者负担。每次查同一对象，均为三值判断。
否定仅排除所问条件。相互冲突的同一事实材料应录为未定，不推导许可或责任。
-/
namespace CnLaw.Semantics.FloodControl.Management
open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.LocalOrgans (localGovernmentType)

@[legal_auxiliary "将三值析取成立展开成命题析取，供多个条文证明复用"]
private theorem either (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

/-! ## 第16条第3、4款 -/

/-- 对拟建工矿工程，依次核一般禁令的文字范围、特殊程序触发、两项程序是否齐备。 -/
@[legal_model] def reserve : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_028", "2016-07-02"⟩ 16 "3"
        "前款规划保留区内不得建设与防洪无关的工矿工程设施；在特殊情况下，国家工矿建设项目确需占用前款规划保留区内的土地的，应当按照国家规定的基本建设程序报请批准，并征求有关水行政主管部门的意见。"
     supporting := [⟨.inEdition ⟨"cn_05_028", "2016-07-02"⟩ 16 "4"
        "防洪规划确定的扩大或者开辟的人工排洪道用地范围内的土地，经省级以上人民政府土地管理部门和水行政主管部门会同有关部门、有关地区核定，报省级以上人民政府按照国务院规定的权限批准后，可以划定为规划保留区，适用前款规定。", .relatedProvision, "人工排洪道用地依法划定后也适用前款。"⟩]
     methods := [.literal, .systematic]
     conclusion := "无关性限定一般禁令。特殊情形下国家工矿项目确需占地时，报请批准与征求意见缺一不可。"
     scopeNote := "只核已划定区域的占地。两组条件分别输出，不把报请当成获批或直接解除禁令。"
     externalFacts := ["用地在区内、与防洪无关、特殊情况、国家工矿项目、确需占用、程序事实。"] },
   fun inside unrelated special national necessary submitted consulted =>
     let trigger := inside.and (special.and (national.and necessary))
     (inside.and unrelated, trigger, trigger.and (submitted.and consulted))⟩

theorem reserve_steps (i u s n c b w : FactStatus) :
    (reserve.expected i u s n c b w).2.2 = .established ↔
      (i = .established ∧ s = .established ∧ n = .established ∧ c = .established) ∧
      b = .established ∧ w = .established := by
  simp only [reserve, FactStatus.and_eq_established_iff]

/-- 即使已报请，缺少征求意见仍不能证成程序齐备。 -/
theorem reserve_overlap (w : FactStatus) :
    reserve.expected .established .established .established .established
      .established .established w = (.established, .established, w) := by
  cases w <;> rfl

/-! ## 第22条第2款前两类行为 -/

/-- 前两项查建设对象，后两项查倾倒物。 -/
@[legal_model, legal_non_action] inductive ObjectKind where
  | building | structureWork | rubbish | spoil
  deriving DecidableEq

@[legal_model] def objects : LegalModel (List ObjectKind) :=
  ⟨{ source := .inEdition ⟨"cn_05_028", "2016-07-02"⟩ 22 "2"
        "禁止在河道、湖泊管理范围内建设妨碍行洪的建筑物、构筑物，倾倒垃圾、渣土"
     methods := [.literal]
     conclusion := "按建设与倾倒分别列出对象。"
     scopeNote := "不含后续影响河势等活动。" },
   [.building, .structureWork, .rubbish, .spoil]⟩

@[legal_model] def objectTerms : LegalModel.EnumerationMapping objects :=
  { entries := [("建筑物", [.building]), ("构筑物", [.structureWork]),
                ("垃圾", [.rubbish]), ("渣土", [.spoil])] }

@[legal_model] def prohibited : LegalModel (ObjectKind → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := objects.reading.source
     methods := [.literal]
     conclusion := "妨碍行洪限定建设对象，不给倾倒另加阻洪条件。"
     scopeNote := "以相应建设或倾倒行为为查询对象，仅核本分句。"
     externalFacts := ["已识别的对象、是否在河道或湖泊管理范围、是否妨碍行洪。"] },
   fun kind inside blocks => match kind with
     | .building | .structureWork => inside.and blocks
     | .rubbish | .spoil => inside⟩

theorem obstruction_scope (i b : FactStatus) :
    (prohibited.expected .building i b = .established ↔ i = .established ∧ b = .established) ∧
    prohibited.expected .structureWork i b = prohibited.expected .building i b ∧
    prohibited.expected .rubbish i b = i ∧ prohibited.expected .spoil i b = i := by
  cases i <;> cases b <;> decide

/-! ## 第23条，两类禁止与河道报批 -/

/-- 河道围垦申请。层级按受报人民政府相对省级的高低输入，未核明传 none。
依次输出是否具备报请的前置条件、是否满足含顺序和层级的批准路径。 -/
@[legal_model] def riverReview : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      Option Ordering → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_028", "2016-07-02"⟩ 23 "2"
        "禁止围垦河道。确需围垦的，应当进行科学论证，经水行政主管部门确认不妨碍行洪、输水后，报省级以上人民政府批准。"
     methods := [.literal]
     conclusion := "科学论证及水行政主管部门对行洪、输水两方面的确认均须具备。确认后报批，省级本身在内。"
     scopeNote := "仅查本款禁止的例外路径。层级达到下限不单独证明有权或已批准。"
     externalFacts := ["确需、科学论证、分别确认不妨碍行洪和输水、报请在确认之后、受报政府层级、该政府批准。"] },
   fun need study flood transfer afterConfirmation level approval =>
     let ready := need.and (study.and (flood.and transfer))
     let rank := match level with
       | none => FactStatus.undetermined
       | some .lt => .negated
       | some .eq | some .gt => .established
     (ready, ready.and (afterConfirmation.and (rank.and approval)))⟩

/-- 同一项目可同时涉及湖与河。分别输出围湖造地禁令和未满足例外条件的围河禁令。 -/
@[legal_model] def reclamation : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → Option Ordering → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_028", "2016-07-02"⟩ 23 "1" "禁止围湖造地。"
     supporting := [⟨riverReview.reading.source, .relatedProvision, "确需围垦的程序限于河道。"⟩]
     methods := [.literal, .systematic]
     conclusion := "河道确需围垦的报批路径不能扩张到围湖造地。"
     scopeNote := "只查拟实施项目，不评价已经围垦后的治理。"
     externalFacts := ["围湖造地、围垦河道及该河道的论证、确认、报批事实。"] },
   fun lake river n s f t a l p =>
     (lake, river.and (riverReview.expected n s f t a l p).2.not)⟩

theorem lake_independent (p : FactStatus) :
    reclamation.expected .established .established .established .established
      .established .established .established (some .eq) p = (.established, p.not) ∧
    reclamation.expected .established .established .established .established
      .established .established .established (some .lt) p = (.established, .established) := by
  cases p <;> decide

theorem river_path (n s f t a p : FactStatus) (l : Option Ordering) :
    (riverReview.expected n s f t a l p).2 = .established ↔
      (n = .established ∧ s = .established ∧ f = .established ∧ t = .established) ∧
      a = .established ∧ (l = some .eq ∨ l = some .gt) ∧ p = .established := by
  cases l with
  | none => simp [riverReview, FactStatus.and_eq_established_iff]
  | some l => cases l <;> simp [riverReview, FactStatus.and_eq_established_iff]

theorem unknown_rank (n s f t a p : FactStatus) :
    (riverReview.expected n s f t a none p).2 ≠ .established ∧
    (riverReview.expected .established .established .established .established
      .established none p).2 = FactStatus.undetermined.and p := by
  constructor
  · simp [river_path]
  · cases p <;> rfl

example : riverReview.expected .established .established .established .established
    .negated (some .eq) .established = (.established, .negated) := by decide

/-! ## 第27条，建设单位办理手续和开工的条件 -/

/-- 对同一工程依次查是否落入第1款、方案同意、占地、跨越、穿床和手续前位置界限批准。
输出开工禁令、位置界限审批准入要求及该要求未满足。 -/
@[legal_model] def works : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_028", "2016-07-02"⟩ 27 "1"
        "建设跨河、穿河、穿堤、临河的桥梁、码头、道路、渡口、管道、缆线、取水、排水等工程设施，应当符合防洪标准、岸线规划、航运要求和其他技术要求，不得危害堤防安全、影响河势稳定、妨碍行洪畅通；其工程建设方案未经有关水行政主管部门根据前述防洪要求审查同意的，建设单位不得开工建设。"
     supporting := [⟨.inEdition ⟨"cn_05_028", "2016-07-02"⟩ 27 "2"
        "前款工程设施需要占用河道、湖泊管理范围内土地，跨越河道、湖泊空间或者穿越河床的，建设单位应当经有关水行政主管部门对该工程设施建设的位置和界限审查批准后，方可依法办理开工手续", .relatedProvision, "三类空间关系另触发办理开工手续的限制。"⟩]
     methods := [.literal, .systematic]
     conclusion := "方案未经审查同意不得开工。占地、跨越、穿床任一成立即另查位置和界限的事先批准。"
     scopeNote := "第1款工程范围含等字，由外部核定。未核施工安排和各项技术要求。"
     externalFacts := ["工程归类、有关水行政主管部门的方案同意、三种空间关系及办理手续前位置和界限获批。"] },
   fun covered scheme land span bed prior =>
     let site := covered.and (land.or (span.or bed))
     (covered.and scheme.not, site, site.and prior.not)⟩

theorem site_trigger (c s l x b p : FactStatus) :
    (works.expected c s l x b p).2.2 = .established ↔
      (c = .established ∧ (l = .established ∨ x = .established ∨ b = .established)) ∧
      p = .negated := by
  cases p <;> simp [works, FactStatus.and_eq_established_iff, either, FactStatus.not]

theorem distinct_reviews (l x : FactStatus) :
    works.expected .established .established l x .established .negated =
      (.negated, .established, .established) ∧
    works.expected .established .negated l x .established .established =
      (.established, .established, .negated) := by
  cases l <;> cases x <;> decide

/-! ## 第32条，安全建设和直接受益者义务 -/

@[legal_model] def organizers : LegalModel (List OrgType) :=
  ⟨{ source := .inEdition ⟨"cn_05_028", "2016-07-02"⟩ 32 "1"
        "洪泛区、蓄滞洪区所在地的省、自治区、直辖市人民政府应当组织有关地区和部门"
     methods := [.literal]
     conclusion := "省、自治区、直辖市人民政府共用地方人民政府类别，层级与所在地另核。"
     scopeNote := "仅定位组织安全建设的机关类别。" }, [localGovernmentType]⟩

@[legal_model] def organizerTerms : LegalModel.EnumerationMapping organizers :=
  { entries := [("省、自治区、直辖市人民政府", [localGovernmentType])] }

@[legal_model, legal_organization_use] def organizerRefs :
    OrganizationReferences organizerTerms := ⟨fun t => some (.organizationType t)⟩

/-- 就一地及当地居民，分别查制定计划、控制人口增长和有计划组织外迁的义务。
主体身份未证实时不对该主体下结论。 -/
@[legal_model] def safety : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_028", "2016-07-02"⟩ 32 "1"
        "洪泛区、蓄滞洪区所在地的省、自治区、直辖市人民政府应当组织有关地区和部门，按照防洪规划的要求，制定洪泛区、蓄滞洪区安全建设计划，控制蓄滞洪区人口增长，对居住在经常使用的蓄滞洪区的居民，有计划地组织外迁，并采取其他必要的安全保护措施。"
     methods := [.literal]
     conclusion := "两区均须组织制定安全建设计划。人口控制限于蓄滞洪区，居民外迁再看经常使用。"
     scopeNote := "只查所在地省、自治区、直辖市人民政府的组织义务，不直接命令个人迁出。"
     externalFacts := ["所在地省级政府身份、当地是否洪泛区、是否蓄滞洪区、是否经常使用。"] },
   fun actor plain detention frequent =>
     if actor = .established then
       (plain.or detention, detention, detention.and frequent)
     else (.undetermined, .undetermined, .undetermined)⟩

theorem organizer_unverified (actor p d f : FactStatus) (h : actor ≠ .established) :
    safety.expected actor p d f = (.undetermined, .undetermined, .undetermined) := by
  simp [safety, h]

theorem relocation (p d f : FactStatus) :
    (safety.expected .established p d f).2.2 = .established ↔
      d = .established ∧ f = .established := by
  simp [safety, FactStatus.and_eq_established_iff]

theorem plain_only (f : FactStatus) :
    safety.expected .established .established .negated f =
      (.established, .negated, .negated) := by cases f <;> rfl

/-- 补偿、救助义务的候选主体。 -/
@[legal_model, legal_non_action] inductive Beneficiary where
  | region | unit
  deriving DecidableEq

@[legal_model] def beneficiaries : LegalModel (List Beneficiary) :=
  ⟨{ source := .inEdition ⟨"cn_05_028", "2016-07-02"⟩ 32 "2"
        "因蓄滞洪区而直接受益的地区和单位，应当对蓄滞洪区承担国家规定的补偿、救助义务。"
     methods := [.literal]
     conclusion := "地区与单位是并列的主体类别。"
     scopeNote := "仅查直接受益者义务，不涉及建立制度的机关。" }, [.region, .unit]⟩

@[legal_model] def beneficiaryTerms : LegalModel.EnumerationMapping beneficiaries :=
  { entries := [("地区", [.region]), ("单位", [.unit])] }

@[legal_model] def assistance : LegalModel
    (Option Beneficiary → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := beneficiaries.reading.source
     methods := [.literal]
     conclusion := "对两类主体均须核受益源于该蓄滞洪区且具有直接性。"
     scopeNote := "未能归入两类的主体留待核定，不计算金额。"
     externalFacts := ["主体归类、因该区受益、受益关系的直接性。"] },
   fun who benefit direct => match who with
     | none => .undetermined
     | some _ => if benefit = .negated ∧ direct = .established then .undetermined
                 else benefit.and direct⟩

theorem assistance_scope (b d : FactStatus) (k : Beneficiary) :
    assistance.expected none b d = .undetermined ∧
    (assistance.expected (some k) b d = .established ↔ b = .established ∧ d = .established) ∧
    assistance.expected (some k) .negated .established = .undetermined := by
  cases b <;> cases d <;> simp [assistance, FactStatus.and]

/-! ## 第33条第1款，与第27条第1款联核 -/

/-- 评价与报告的履行材料。批准仅指有关水行政主管部门在开工前的审查批准。 -/
@[legal_model] structure Report where
  floodOnProject : FactStatus
  projectOnControl : FactStatus
  compiled : FactStatus
  defenses : FactStatus
  approved : FactStatus

/-- 依次输出义务触发、四项工作齐备、建设单位受开工禁令约束。 -/
@[legal_model] def assessment : LegalModel
    (FactStatus → FactStatus → FactStatus → Report → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_028", "2016-07-02"⟩ 33 "1"
        "在洪泛区、蓄滞洪区内建设非防洪建设项目，应当就洪水对建设项目可能产生的影响和建设项目对防洪可能产生的影响作出评价，编制洪水影响评价报告，提出防御措施。洪水影响评价报告未经有关水行政主管部门审查批准的，建设单位不得开工建设。"
     methods := [.literal]
     conclusion := "任一区内非防洪建设均须双向评价、编制报告、提出防御措施。开工禁令另看报告批准。"
     scopeNote := "未编却称获批时，批准事实待核。材料内容与审批事实分查，不裁判审批效力。"
     externalFacts := ["洪泛区、蓄滞洪区、非防洪项目、两向评价、报告编制、提出措施及审查批准。"] },
   fun plain detention nonFlood r =>
     let duty := (plain.or detention).and nonFlood
     let complete := (r.floodOnProject.and r.projectOnControl).and (r.compiled.and r.defenses)
     let bar := if r.compiled = .negated ∧ r.approved = .established then
                  FactStatus.undetermined else r.approved.not
     (duty, duty.and complete, duty.and bar)⟩

theorem assessment_complete (p d n : FactStatus) (r : Report) :
    (assessment.expected p d n r).2.1 = .established ↔
      ((p = .established ∨ d = .established) ∧ n = .established) ∧
      (r.floodOnProject = .established ∧ r.projectOnControl = .established) ∧
      r.compiled = .established ∧ r.defenses = .established := by
  simp only [assessment, FactStatus.and_eq_established_iff, either]

theorem report_bar (p d n : FactStatus) (r : Report) :
    (assessment.expected p d n r).2.2 = .established ↔
      ((p = .established ∨ d = .established) ∧ n = .established) ∧ r.approved = .negated := by
  rcases r with ⟨a,b,c,m,v⟩
  cases v <;> cases c <;>
    simp [assessment, FactStatus.and_eq_established_iff, either, FactStatus.not]

theorem conflicting_report (a b m : FactStatus) :
    assessment.expected .negated .established .established
      ⟨a,b,.negated,m,.established⟩ = (.established, .negated, .undetermined) := by
  cases a <;> cases b <;> rfl

/-- 同时属于两条的项目，方案同意与报告批准不能互相代替。 -/
theorem independent_bars (l x b p : FactStatus) :
    (works.expected .established .established l x b p).1 = .negated ∧
    assessment.expected .established .negated .established
      ⟨.established,.established,.established,.established,.negated⟩ =
      (.established, .established, .established) ∧
    (works.expected .established .negated l x b p).1 = .established ∧
    (assessment.expected .established .negated .established
      ⟨.established,.established,.established,.established,.established⟩).2.2 = .negated := by
  exact ⟨rfl, rfl, rfl, rfl⟩

example (a b c m : FactStatus) :
    (assessment.expected .established .negated .established
      ⟨a,b,c,m,.undetermined⟩).2.2 = .undetermined := by cases c <;> rfl

-- 主引和转引的条款路径分别回归，避免把相邻条文误作同一规则。
example :
    [reserve.reading.source, objects.reading.source, reclamation.reading.source,
     riverReview.reading.source, works.reading.source, organizers.reading.source,
     safety.reading.source, beneficiaries.reading.source, assessment.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(16,"3"), (22,"2"), (23,"1"), (23,"2"), (27,"1"), (32,"1"), (32,"1"),
     (32,"2"), (33,"1")] := by rfl

example :
    (reserve.reading.supporting ++ works.reading.supporting).map
      (fun s => (s.source.provision.article, s.source.provision.paragraph)) =
    [(16,"4"), (27,"2")] := by rfl

example : organizerRefs.referent localGovernmentType =
    some (.organizationType localGovernmentType) := by rfl

end CnLaw.Semantics.FloodControl.Management
