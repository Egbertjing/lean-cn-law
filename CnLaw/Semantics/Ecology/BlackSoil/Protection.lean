import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-!
# 中华人民共和国黑土地保护法（2022-06-24 通过，2022-08-01 施行）
https://www.mee.gov.cn/ywgz/fgbz/fl/202303/t20230314_1019525.shtml

第2、4、5条区分现状、历史修复与永久基本农田。第17条核对管护。
第21、31条分别检查建设占用和补贴裁量。每次核对同一地块、同一事项，
证据不足或同一事实证据冲突记为未定。条件否定不推出免责或其他用途获准。
-/
namespace CnLaw.Semantics.BlackSoil.Protection
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的等价式"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的等价式"]
private theorem denied (a : FactStatus) :
    a.not = .established ↔ a = .negated := by cases a <;> decide

/-- 地域键采用已核实的省级全称，不用地名片段推断地块归属。 -/
@[legal_model] def regions : LegalModel (List TerritoryId) :=
  ⟨{ source := ⟨⟨.registered "cn_07_021", "2022-08-01", 2, "2"⟩,
        "黑龙江省、吉林省、辽宁省、内蒙古自治区"⟩
     methods := [.literal]
     conclusion := "四省区限定地域外界，仍须核实相关区域。"
     scopeNote := "仅第2条第2款的地域列举。" },
   [⟨"黑龙江省"⟩, ⟨"吉林省"⟩, ⟨"辽宁省"⟩, ⟨"内蒙古自治区"⟩]⟩

@[legal_model] def regionTerms : LegalModel.EnumerationMapping regions where
  entries := [("黑龙江省", [⟨"黑龙江省"⟩]), ("吉林省", [⟨"吉林省"⟩]),
    ("辽宁省", [⟨"辽宁省"⟩]), ("内蒙古自治区", [⟨"内蒙古自治区"⟩])]

@[legal_model, legal_non_action] inductive HumusColor where
  | black | darkBlack
  deriving DecidableEq

@[legal_model] def colors : LegalModel (List HumusColor) :=
  ⟨{ source := regions.reading.source.atPosition 2 "2" "黑色或者暗黑色"
     methods := [.literal]
     conclusion := "两种腐殖质表土层颜色为选择关系。"
     scopeNote := "仅指腐殖质表土层。" }, [.black, .darkBlack]⟩

@[legal_model] def colorTerms : LegalModel.EnumerationMapping colors where
  entries := [("黑色", [.black]), ("暗黑色", [.darkBlack])]

/-- 省级归属不明或冲突用 none。相关区域指该省区内的具体范围。
两种颜色均指腐殖质表土层。 -/
@[legal_model] structure Parcel where
  province : Option TerritoryId
  relevant : FactStatus
  humus : HumusColor → FactStatus
  good : FactStatus
  fertile : FactStatus
  cultivated : FactStatus

@[legal_model] def current : LegalModel (Parcel → FactStatus) :=
  ⟨{ source := regions.reading.source.atPosition 2 "2"
       "本法所称黑土地，是指黑龙江省、吉林省、辽宁省、内蒙古自治区（以下简称四省区）的相关区域范围内具有黑色或者暗黑色腐殖质表土层，性状好、肥力高的耕地。"
     methods := [.literal]
     conclusion := "表土颜色择一，地域、性状、肥力和耕地属性须同时具备。"
     scopeNote := "仅查现状定义，不代替保护范围的行政确定。"
     externalFacts := ["省级全称、所在区域、土壤与地类均由外部核定。"] },
   fun p =>
     let location := match p.province with
       | none => FactStatus.undetermined
       | some t => FactStatus.ofBool (decide (t ∈ regions.expected))
     location.and (p.relevant.and ((colors.expected.foldr (fun c r => (p.humus c).or r) .negated).and
       (p.good.and (p.fertile.and p.cultivated))))⟩

theorem current_iff (p : Parcel) :
    current.expected p = .established ↔
      (∃ t ∈ regions.expected, p.province = some t) ∧ p.relevant = .established ∧
      (p.humus .black = .established ∨ p.humus .darkBlack = .established) ∧
      p.good = .established ∧ p.fertile = .established ∧ p.cultivated = .established := by
  cases h : p.province with
  | none => simp [current, h, FactStatus.and_eq_established_iff]
  | some t =>
    by_cases ht : t ∈ regions.expected <;>
      simp [current, h, ht, FactStatus.and_eq_established_iff, either, colors, FactStatus.ofBool]

example : current.expected ⟨some ⟨"吉林省"⟩, .established,
    (fun c => if c = .darkBlack then .established else .negated),
    .established, .established, .established⟩ = .established := by decide

theorem unknown_province (p : Parcel) (h : p.province = none)
    (ok : p.relevant.and ((colors.expected.foldr (fun c r => (p.humus c).or r) .negated).and
      (p.good.and (p.fertile.and p.cultivated))) = .established) :
    current.expected p = .undetermined := by
  simp only [current, h, ok]
  rfl

/-- 保留官方网页与固定镜像中的“修恢复”字样。仅查原则纳入的依据。 -/
@[legal_model] def historical : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := regions.reading.source.atPosition 4 "2"
       "历史上属黑土地的，除确无法修复的外，原则上都应列入黑土地保护范围进行修恢复。"
     methods := [.literal]
     conclusion := "历史属性独立核定。确无法修复构成例外，例外待核时保留未定。"
     scopeNote := "不推断实际划界或禁止修复。"
     externalFacts := ["历史属性、确无法修复的认定。"] },
   fun past impossible => past.and impossible.not⟩

theorem restoration_iff (p i : FactStatus) :
    historical.expected p i = .established ↔ p = .established ∧ i = .negated := by
  simp only [historical, FactStatus.and_eq_established_iff, denied]

/-- 现状已经不符合耕地要件，仍可能有历史修复依据。 -/
theorem lost_cropland (p : Parcel) (h : p.cultivated = .negated) :
    current.expected p = .negated ∧ historical.expected .established .negated = .established ∧
    historical.expected .established .undetermined = .undetermined := by
  have stop (x : FactStatus) : x.and .negated = .negated := by cases x <;> rfl
  simp only [current, h, stop]
  exact ⟨trivial, rfl, rfl⟩

@[legal_model] def permanent : LegalModel (Parcel → FactStatus → FactStatus) :=
  ⟨{ source := regions.reading.source.atPosition 5 "2"
       "黑土层深厚、土壤性状良好的黑土地应当按照规定的标准划入永久基本农田"
     methods := [.literal, .systematic]
     supporting := [⟨current.reading.source, .relatedProvision, "沿用同一地块的性状和黑土地定义。"⟩]
     conclusion := "在现状定义上再查黑土层是否深厚，触发按规定标准划入的要求。"
     scopeNote := "不判定实际划入或自行设置厚度阈值。"
     externalFacts := ["同一调查中的性状好与土壤性状良好共用认定，深厚程度另核。"] },
   fun p deep => (current.expected p).and deep⟩

theorem designation_iff (p : Parcel) (d : FactStatus) :
    permanent.expected p d = .established ↔ current.expected p = .established ∧ d = .established := by
  simp only [permanent, FactStatus.and_eq_established_iff]

example (p : Parcel) (h : current.expected p = .established) :
    permanent.expected p .undetermined = .undetermined := by
  simp only [permanent, h, FactStatus.established_and]

/-- 第17条两款共用的主体。集体经济组织同时出现在两款中。 -/
@[legal_model, legal_non_action] inductive Actor where
  | collective | committee | group | enterprise | cooperative | household
  deriving DecidableEq

@[legal_model] def supervisors : LegalModel (List Actor) :=
  ⟨{ source := regions.reading.source.atPosition 17 "2" "农村集体经济组织、村民委员会和村民小组"
     methods := [.literal]
     conclusion := "这三类组织负有监督承包方等职责。"
     scopeNote := "不据此认定特定合同的发包方。" },
   [.collective, .committee, .group]⟩

@[legal_model] def supervisorTerms : LegalModel.EnumerationMapping supervisors where
  entries := [("农村集体经济组织", [.collective]), ("村民委员会", [.committee]), ("村民小组", [.group])]

@[legal_model, legal_organization_use] def committeeRef : OrganizationReferences supervisorTerms :=
  ⟨fun
    | .committee => some (.organizationType Constitution.LocalOrgans.villageCommitteeType)
    | _ => none⟩

@[legal_model] def stewards : LegalModel (List Actor) :=
  ⟨{ source := regions.reading.source.atPosition 17 "3" "农村集体经济组织、农业企业、农民专业合作社、农户等"
     methods := [.literal]
     conclusion := "明列四类，其他主体是否属于等的范围须另核。"
     scopeNote := "不由身份推定履行情况。" },
   [.collective, .enterprise, .cooperative, .household]⟩

@[legal_model] def stewardTerms : LegalModel.EnumerationMapping stewards where
  entries := [("农村集体经济组织", [.collective]), ("农业企业", [.enterprise]),
    ("农民专业合作社", [.cooperative]), ("农户", [.household])]

/-- 仅在主体已核实时检查履行。未知、范围外或归属证据冲突均不评价。 -/
@[legal_auxiliary "将三值事实的评价限制在已确认适用的对象上"]
private def assess (applies result : FactStatus) : FactStatus :=
  if applies = .established then result else .undetermined

@[legal_auxiliary "受适用条件限制的三值评价成立条件"]
private theorem assessed (a r : FactStatus) :
    assess a r = .established ↔ a = .established ∧ r = .established := by
  cases a <;> cases r <;> decide

/-- 按实际角色逐项核实身份。末项是制止义务的事实前提，独立于监督履行。 -/
@[legal_model] def oversight : LegalModel
    ((Actor → FactStatus) → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := regions.reading.source.atPosition 17 "2"
       "农村集体经济组织、村民委员会和村民小组应当依法发包农村土地，监督承包方依照承包合同约定的用途合理利用和保护黑土地，制止承包方损害黑土地等行为。"
     methods := [.literal]
     conclusion := "按约定用途合理利用和保护都须监督，另查有无应制止的行为。"
     scopeNote := "不评价发包合法性或制止是否成功。"
     externalFacts := ["主体身份、监督按约合理利用、监督保护、损害等行为。"] },
   fun role use protection harm =>
     let applies := supervisors.expected.foldr (fun a r => (role a).or r) .negated
     (assess applies (use.and protection), assess applies harm)⟩

@[legal_model] def care : LegalModel
    ((Actor → FactStatus) → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := regions.reading.source.atPosition 17 "3"
       "农村集体经济组织、农业企业、农民专业合作社、农户等应当十分珍惜和合理利用黑土地，加强农田基础设施建设，因地制宜应用保护性耕作等技术，积极采取提升黑土地质量和改善农田生态环境的养护措施，依法保护黑土地。"
     methods := [.literal]
     conclusion := "明列身份或另核属于等的范围后，分别查合理利用、设施、适宜技术和养护。"
     scopeNote := "只核四方面措施，不推断补贴资格或认定唯一技术。"
     externalFacts := ["角色及其他适用依据，珍惜和合理利用、加强设施建设、因地制宜应用技术、质量和生态养护。"] },
   fun role other use facilities technique maintenance =>
     assess (stewards.expected.foldr (fun a r => (role a).or r) other)
       (use.and (facilities.and (technique.and maintenance)))⟩

theorem supervision_iff (r : Actor → FactStatus) (u p h : FactStatus) :
    oversight.expected r u p h = (.established, .established) ↔
      ((r .collective = .established ∨ r .committee = .established ∨ r .group = .established) ∧
       u = .established ∧ p = .established) ∧ h = .established := by
  simp [oversight, supervisors, assessed, either, FactStatus.and_eq_established_iff]
  exact fun hr _ _ _ => hr

theorem care_iff (r : Actor → FactStatus) (o u f t m : FactStatus) :
    care.expected r o u f t m = .established ↔
      (r .collective = .established ∨ r .enterprise = .established ∨
       r .cooperative = .established ∨ r .household = .established ∨ o = .established) ∧
      u = .established ∧ f = .established ∧ t = .established ∧ m = .established := by
  simp only [care, stewards, List.foldr, assessed, either, FactStatus.and_eq_established_iff]

example (u f t m : FactStatus) :
    care.expected (fun _ => .negated) .undetermined u f t m = .undetermined := by rfl

/-- 对拟占用黑土地的建设项目查例外条件。否定不产生任何其他用途许可。 -/
@[legal_model] def exceptionMet :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := regions.reading.source.atPosition 21 "1"
       "建设项目不得占用黑土地；确需占用的，应当依法严格审批，并补充数量和质量相当的耕地。"
     methods := [.literal]
     conclusion := "确需、依法严格审批、补充耕地数量相当和质量相当缺一不可。"
     scopeNote := "仅核本款，不替代用地审批决定。"
     externalFacts := ["必要性、审批、补充耕地的数量与质量相当性。"] },
   fun need approval quantity quality => need.and (approval.and (quantity.and quality))⟩

theorem exception_iff (n a q k : FactStatus) :
    exceptionMet.expected n a q k = .established ↔ n = .established ∧ a = .established ∧
      q = .established ∧ k = .established := by
  simp only [exceptionMet, FactStatus.and_eq_established_iff]

/-- 同一项目的行为和后续结果。若否认前行为却肯定其结果，整对证据待核。 -/
@[legal_auxiliary "两项有先后依赖的事实出现矛盾时保留未定"]
private def sequenceStatus (first second : FactStatus) : FactStatus :=
  if first = .negated ∧ second = .established then .undetermined else first.and second

@[legal_auxiliary "相依证据同时成立的等价式"]
private theorem seq (a b : FactStatus) : sequenceStatus a b = .established ↔
    a = .established ∧ b = .established := by cases a <;> cases b <;> decide

/-- 实际占用即评价剥离，与是否满足第一款分开。 -/
@[legal_model] def stripping : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := regions.reading.source.atPosition 21 "2"
       "建设项目占用黑土地的，应当按照规定的标准对耕作层的土壤进行剥离。"
     methods := [.literal, .systematic]
     supporting := [⟨exceptionMet.reading.source, .relatedProvision, "第一款的审批条件没有写入第二款的触发条件。"⟩]
     conclusion := "实际占用即查剥离和达标，不以审批合格为前提。"
     scopeNote := "不评价审批或处罚。"
     externalFacts := ["实际占用、本次剥离及达标事实。"] },
   fun occupied stripped standard => assess occupied (sequenceStatus stripped standard)⟩

/-- 两项输出分别核对项目剥离和项目主体的方案义务。 -/
@[legal_model] def afterUse : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
     FactStatus × FactStatus) :=
  ⟨{ source := regions.reading.source.atPosition 21 "2"
       "建设项目主体应当制定剥离黑土的再利用方案，报自然资源主管部门备案。"
     methods := [.literal, .systematic]
     supporting := [⟨stripping.reading.source, .relatedProvision, "同款实际占用的剥离要求。"⟩]
     conclusion := "另查项目主体制定并报备再利用方案，剥离结果不代替方案履行情况。"
     scopeNote := "限实际占用场景，不判断就近再利用去向、地方办法或罚款。"
     assumptions := ["报备指将本次制定的方案报自然资源主管部门备案。"]
     externalFacts := ["实际占用、项目主体身份、剥离及达标、制定及报备。"] },
   fun occupied responsible stripped standard drafted filed =>
     (stripping.expected occupied stripped standard,
      assess (occupied.and responsible) (sequenceStatus drafted filed))⟩

theorem performance_iff (o r s t d f : FactStatus) :
    afterUse.expected o r s t d f = (.established, .established) ↔
      o = .established ∧ r = .established ∧ s = .established ∧ t = .established ∧
      d = .established ∧ f = .established := by
  simp only [afterUse, stripping, Prod.mk.injEq, assessed, seq, FactStatus.and_eq_established_iff]
  constructor
  · rintro ⟨⟨ho, hs, ht⟩, ⟨_, hr⟩, hd, hf⟩
    exact ⟨ho, hr, hs, ht, hd, hf⟩
  · rintro ⟨ho, hr, hs, ht, hd, hf⟩
    exact ⟨⟨ho, hs, ht⟩, ⟨ho, hr⟩, hd, hf⟩

theorem approval_not_prerequisite (n q k d f : FactStatus) :
    exceptionMet.expected n .negated q k = .negated ∧
    (afterUse.expected .established .established .negated .negated d f).1 = .negated := by
  cases n <;> exact ⟨rfl, rfl⟩

theorem conflicting_records (r : FactStatus) :
    afterUse.expected .established r .negated .established .negated .established =
      (.undetermined, .undetermined) := by cases r <;> decide

theorem wrong_party (s t d f : FactStatus) :
    (afterUse.expected .established .negated s t d f).2 = .undetermined := by rfl

/-- 仅判断可以不予发放的依据。仍不改正须针对同一次批评教育后的同一违反。 -/
@[legal_model] def withholding :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := regions.reading.source.atPosition 31 "3"
       "农业生产经营者未尽到黑土地保护义务，经批评教育仍不改正的，可以不予发放耕地保护相关补贴。"
     methods := [.literal]
     conclusion := "须为农业生产经营者且有未尽义务、批评教育和其后仍不改正，才进入不发放的裁量。"
     scopeNote := "不能由第17条主体名单直接推定经营者身份或实际停发。"
     externalFacts := ["农业生产经营者身份、未尽义务、批评教育、教育后仍不改正。"] },
   fun operator failed educated persists =>
     assess operator (sequenceStatus (failed.and educated) persists)⟩

theorem discretion_iff (o v e p : FactStatus) :
    withholding.expected o v e p = .established ↔
      o = .established ∧ v = .established ∧ e = .established ∧ p = .established := by
  simp only [withholding, assessed, seq, FactStatus.and_eq_established_iff, and_assoc]

theorem education_boundary (o : FactStatus) :
    withholding.expected o .established .negated .established = .undetermined ∧
    withholding.expected o .established .undetermined .established = .undetermined := by
  cases o <;> decide

theorem disputed_failure (o e : FactStatus) :
    withholding.expected o .negated e .established = .undetermined := by
  cases o <;> cases e <;> decide

example : withholding.expected .established .established .established .negated = .negated := by rfl
example : withholding.expected .established .established .negated .negated = .negated := by rfl

-- 逐项锁定条款，避免保留计算却错引相邻条款或丢失村委会组织引用。
example : committeeRef.referent .committee =
    some (.organizationType Constitution.LocalOrgans.villageCommitteeType) := by rfl

example :
    [regions.reading.source, colors.reading.source, current.reading.source,
     historical.reading.source, permanent.reading.source,
     supervisors.reading.source, stewards.reading.source,
     oversight.reading.source, care.reading.source, exceptionMet.reading.source,
     stripping.reading.source, afterUse.reading.source, withholding.reading.source].map
       (fun s => (s.provision.article, s.provision.paragraph)) =
    [(2,"2"), (2,"2"), (2,"2"), (4,"2"), (5,"2"),
     (17,"2"), (17,"3"), (17,"2"), (17,"3"), (21,"1"), (21,"2"), (21,"2"), (31,"3")] := by rfl

end CnLaw.Semantics.BlackSoil.Protection
