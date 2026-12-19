import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

/-!
# 形式化范围：《中华人民共和国军人地位和权益保障法》（2021 年制定，2021-08-01 起施行）

本模块面向全国性法律目录中尚未覆盖的《中华人民共和国军人地位和权益保障法》（`cn_04_075`，
2021 年 6 月 10 日第十三届全国人民代表大会常务委员会第二十九次会议通过，中华人民共和国主席令第八十六号公布，
2021 年 8 月 1 日起施行），对其第 2、32、34、38、42、44、48、50、52、53、57、60、61、62、66、67、68、69、71 条的
核心规则进行纯 Lean 4 形式化建模与性质证明：
1. 施行时间边界（第 71 条）；
2. 现役军人及武警部队适用范围与退役分流（第 2、44、69 条）以及军人家属与三类遗属的法定外延不对称（第 68 条）；
3. 荣誉终身享有与撤销双重法定门槛（第 32 条第 2 款）；
4. 待遇保障法定分轨：薪酬双轨（第 34 条）、休假经济补偿、配偶探亲假保护与探亲路费范围差异（第 38 条）、随军落户职级门槛（第 42 条）；
5. 抚恤优待差异化门槛：死亡抚恤烈士褒扬金专属差异（第 48 条）、住房优先解决与优惠两层门槛（第 50 条）、配偶就业安置及病故军人遗属缺口与国企/民企强制性分流（第 52、53 条）、交通优待三轨分流（第 57 条）；
6. 司法优先、法律援助与司法救助、检察公益诉讼三重实质要件及民行刑责任并行（第 60、61、62、66、67 条）。

## 计量口径与建模约束
- **日期边界**：先校验公历 `YYYYMMDD` 日期，再与施行日（`20210801`）比较；
- **三值认识状态**：是否服现役、法定事由/法定程序、工作需要、符合规定条件、公益诉讼实质要件等外部事实均采用
  `CnLaw.Organization.FactStatus` 与 `Option` 表达，缺证保持 `.undetermined`，绝不静默归入成立或否定；
- **法律术语相对性**：本模块所定义的“军人家属”“遗属”等术语严格限定于本法第 68 条作用域，不与《民法典》《刑法》或《退役军人保障法》中的同名近义概念合并。

## 建模边界（未建模事项）
- “符合规定条件”“有条件的民营企业”“适当比例”“严重影响军人有效履行职责使命”“社会公共利益受到损害”等开放裁量认定作为外部输入；
- 军人工资待遇标准、烈士评定与残疾等级评定具体标准、住房公积金与随军落户细则由国务院、中央军事委员会及相关部门另行规定，不在本模块硬编码；
- 第 52 条第 2 款“优先安排就业”未列病故军人遗属之规范差异（对比第 50、57、60、61、68 条三类遗属并列口径）按“反隐藏冲突铁律”忠实建模并证出差异定理，具体定性（`interpretiveGap` 或 `constructiveLeave`）留待法学复核。
-/

namespace CnLaw.Semantics.ServicememberStatus
open CnLaw CnLaw.Organization

/-! ## 一、施行时间边界（第 71 条） -/

/-- 法定施行日期：2021 年 8 月 1 日（`YYYYMMDD`）。 -/
@[legal_model] def effectiveDate : Nat := 20210801

/-- 判断本法当日是否已施行。无效公历日期一律返回 `false`。 -/
@[legal_model] def inForceOn (ymd : Nat) : Bool :=
  (TimePeriod.Ymd.ofDay? ymd).isSome && decide (effectiveDate ≤ ymd)

@[legal_source] def sourceArt71p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_075", "2021-08-01", 71, "1"⟩
  quotation := "本法自2021年8月1日起施行。"

@[legal_model] def effectiveDateBinding : LegalModel (Nat × (Nat → Bool)) :=
  ⟨{ source := sourceArt71p1
     methods := [.literal]
     conclusion := "本法自 2021 年 8 月 1 日起施行，此前尚未生效，当日及之后处于现行施行状态。"
     scopeNote := "仅刻画整法施行起点，不涉及个案溯及力或后续修法。"
     assumptions := ["仅比较通过公历校验的 YYYYMMDD 整数，无效日期返回 false。"] },
   (effectiveDate, inForceOn)⟩

/-- 第 71 条充要定理：本法于指定日期已施行，当且仅当输入为合法公历日期且不早于 20210801。 -/
theorem art71_in_force_iff (ymd : Nat) :
    inForceOn ymd = true ↔ (TimePeriod.Ymd.ofDay? ymd).isSome = true ∧ 20210801 ≤ ymd := by
  rw [inForceOn, Bool.and_eq_true]
  exact and_congr Iff.rfl decide_eq_true_iff

/-- 第 71 条临界日期回归：2021-07-31 未施行，2021-08-01 施行。 -/
example : inForceOn 20210731 = false ∧ inForceOn 20210801 = true := by decide

-- 拒绝无效日期，并确认闰年的 2 月 29 日可通过校验。
example : inForceOn 20210832 = false := by decide
example : inForceOn 20219999 = false := by decide
example : inForceOn 20211301 = false := by decide
example : inForceOn 20230229 = false := by decide
example : inForceOn 20240229 = true := by decide

/-! ## 二、主体界定与法定外延不对称（第 2、44、68、69 条） -/

/-- 第 2 条与第 69 条规定的适用武装力量序列。 -/
@[legal_model, legal_non_action] inductive ArmedForceBranch where
  /-- 中国人民解放军（第 2 条）。 -/
  | pla
  /-- 中国人民武装警察部队（第 69 条）。 -/
  | armedPolice
  deriving DecidableEq, Repr

/-- 第 2 条与第 69 条规定的现役人员职级类别（解放军：军官/军士/义务兵；武警：警官/警士/义务兵）。 -/
@[legal_model, legal_non_action] inductive RankCategory where
  /-- 军官（武警部队对应警官）。 -/
  | officer
  /-- 军士（武警部队对应警士）。 -/
  | nonCommissionedOfficer
  /-- 义务兵。 -/
  | conscript
  deriving DecidableEq, Repr

/-- 依第 2 条与第 69 条判定人员是否属于本法“军人”或“适用本法”的现役人员范围。
非现役（含已依法退出现役，依第 44 条适用退役军人保障法律法规）返回 `.negated`；
未否定现役且序列、类别或服现役状态任一未核定则保留 `.undetermined`。 -/
@[legal_model] def coveredActivePersonnel
    (branch : Option ArmedForceBranch)
    (rank : Option RankCategory)
    (onActiveDuty : FactStatus) : FactStatus :=
  let branchStatus : FactStatus :=
    match branch with
    | none => .undetermined
    | some .pla | some .armedPolice => .established
  let rankStatus : FactStatus :=
    match rank with
    | none => .undetermined
    | some _ => .established
  FactStatus.all [branchStatus, rankStatus, onActiveDuty]

/-- 依第 44 条判定依法退出现役人员是否转致适用退役军人保障法律法规（非本法第 2/69 条现役军人身份）。 -/
@[legal_model] def routedToVeteransLaw (lawfullyDischarged : FactStatus) : FactStatus :=
  lawfullyDischarged

@[legal_source] def sourceArt2p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_075", "2021-08-01", 2, "1"⟩
  quotation := "本法所称军人，是指在中国人民解放军服现役的军官、军士、义务兵等人员。"

@[legal_source] def sourceArt44p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_075", "2021-08-01", 44, "1"⟩
  quotation := "国家对依法退出现役的军人，依照退役军人保障法律法规的有关规定，给予妥善安置和相应优待保障。"

@[legal_source] def sourceArt69p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_075", "2021-08-01", 69, "1"⟩
  quotation := "中国人民武装警察部队服现役的警官、警士和义务兵等人员，适用本法。"

@[legal_model] def activePersonnelBinding :
    LegalModel ((Option ArmedForceBranch → Option RankCategory → FactStatus → FactStatus) ×
      (FactStatus → FactStatus)) :=
  ⟨{ source := sourceArt2p1
     methods := [.literal, .systematic]
     conclusion := "第 2 条界定解放军服现役的军官、军士、义务兵等人员为本法军人，第 69 条将武警部队服现役的警官、警士和义务兵等人员纳入适用范围；第 44 条明确依法退出现役的军人依照退役军人保障法律法规安置优待。"
     scopeNote := "仅针对明列的三类现役职级与两支武装力量；“等人员”的兜底外延（如军队院校现役学员）需依配套军事法规另行核定。"
     supporting := [
       ⟨sourceArt69p1, .relatedProvision, "第 69 条规定武警部队服现役的警官、警士和义务兵等人员适用本法。"⟩,
       ⟨sourceArt44p1, .relatedProvision, "第 44 条规定依法退出现役的军人依照退役军人保障法律法规予以安置和优待保障。"⟩]
     externalFacts := ["人员所属武装力量序列、职级类别及是否处于服现役状态。"] },
   (coveredActivePersonnel, routedToVeteransLaw)⟩

/-- 第 2 条与第 69 条明列的两支武装力量集合。 -/
@[legal_model] def armedForceBranchScope : LegalModel (List ArmedForceBranch) :=
  ⟨{ source := sourceArt2p1
     methods := [.literal, .systematic]
     conclusion := "本法覆盖中国人民解放军与中国人民武装警察部队服现役人员。"
     scopeNote := "不包括民兵、预备役人员等非现役武装力量成员。"
     supporting := [⟨sourceArt69p1, .relatedProvision, "第 69 条将武警部队现役人员纳入适用范围。"⟩] },
   [.pla, .armedPolice]⟩

/-- 第 2 条与第 69 条武装力量明列词项映射。 -/
@[legal_model] def armedForceBranchMapping : LegalModel.EnumerationMapping armedForceBranchScope :=
  { entries := [("中国人民解放军", [.pla]), ("中国人民武装警察部队", [.armedPolice])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 2 条的解放军名称复用已登记身份。第 69 条的武警部队保留原映射，尚无对应身份登记。 -/
@[legal_model, legal_organization_use] def armedForceBranchRefs :
    OrganizationReferences armedForceBranchMapping :=
  ⟨fun
    | .pla => some (.organization Constitution.StateInstitutions.peoplesLiberationArmyId)
    | .armedPolice => none⟩

/-- 第 2 条明列的现役职级类别集合（第 69 条对应警官、警士、义务兵）。 -/
@[legal_model] def rankCategoryScope : LegalModel (List RankCategory) :=
  ⟨{ source := sourceArt2p1
     methods := [.literal]
     conclusion := "第 2 条明列军官、军士、义务兵三类现役职级（武警部队在第 69 条中对应警官、警士、义务兵）。"
     scopeNote := "不包含“等人员”中未明列的特殊现役人员类别。"
     supporting := [⟨sourceArt69p1, .relatedProvision, "第 69 条对应列出警官、警士和义务兵。"⟩] },
   [.officer, .nonCommissionedOfficer, .conscript]⟩

/-- 第 2 条现役职级类别明列词项映射。 -/
@[legal_model] def rankCategoryMapping : LegalModel.EnumerationMapping rankCategoryScope :=
  { entries := [("军官", [.officer]), ("军士", [.nonCommissionedOfficer]), ("义务兵", [.conscript])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 2、69 条充要定理：人员落入本法现役适用范围，当且仅当序列、职级均已核定且处于服现役状态。 -/
theorem art2_art69_active_personnel_iff (b : Option ArmedForceBranch)
    (r : Option RankCategory) (active : FactStatus) :
    coveredActivePersonnel b r active = .established ↔
      b.isSome ∧ r.isSome ∧ active = .established := by
  cases b with
  | none => cases r with
    | none => cases active <;> decide
    | some r' => cases r' <;> cases active <;> decide
  | some b' => cases b' <;> cases r with
    | none => cases active <;> decide
    | some r' => cases r' <;> cases active <;> decide

/-- 第 2、44、69 条非现役排除定理：未服现役（含已退出现役）人员不属本法现役适用主体。 -/
theorem art2_art69_non_active_negated (b : Option ArmedForceBranch) (r : Option RankCategory) :
    coveredActivePersonnel b r .negated = .negated := by
  cases b with
  | none => cases r with
    | none => decide
    | some r' => cases r' <;> decide
  | some b' => cases b' <;> cases r with
    | none => decide
    | some r' => cases r' <;> decide

/-- 第 2、69 条：缺少职级时，除已确认非现役外，主体资格保持待定。 -/
theorem art2_art69_missing_rank_undetermined (b : Option ArmedForceBranch)
    (active : FactStatus) (h : active ≠ .negated) :
    coveredActivePersonnel b none active = .undetermined := by
  cases b with
  | none => cases active <;> first | contradiction | decide
  | some branch => cases branch <;> cases active <;> first | contradiction | decide

/-- 第 44 条退役分流充要定理：依法退出现役的军人转致适用退役军人保障法律法规，当且仅当依法退出现役事实已查明。 -/
theorem art44_discharged_routed_to_veterans_law_iff (discharged : FactStatus) :
    routedToVeteransLaw discharged = .established ↔ discharged = .established := by
  cases discharged <;> decide

/-- 第 68 条作用域下的亲属关系类别（严格限定于本法，不与《民法典》近亲属概念混淆）。 -/
@[legal_model, legal_non_action] inductive RelativeKind where
  /-- 配偶。 -/
  | spouse
  /-- 父母（扶养人）。 -/
  | parentOrSupporter
  /-- 未成年子女。 -/
  | minorChild
  /-- 不能独立生活的成年子女。 -/
  | dependentAdultChild
  /-- 能独立生活的成年子女（被第 68 条第 2 款“子女”涵盖，但被第 68 条第 1 款军人家属排除）。 -/
  | independentAdultChild
  /-- 由军人承担抚养义务的兄弟姐妹（被第 68 条第 2 款遗属涵盖，但被第 68 条第 1 款军人家属排除）。 -/
  | dependentSibling
  /-- 非由军人承担抚养义务的兄弟姐妹（不在第 68 条两款明列范围内，用作法定边界反例）。 -/
  | independentSibling
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非由军人承担抚养义务的兄弟姐妹不在第68条第1款与第2款明列范围内，用作法定边界反例"]
  RelativeKind.independentSibling

/-- 第 68 条第 1 款：判断是否属于本法所称“军人家属”。 -/
@[legal_model] def isMilitaryFamilyMember : RelativeKind → Bool
  | .spouse => true
  | .parentOrSupporter => true
  | .minorChild => true
  | .dependentAdultChild => true
  | .independentAdultChild => false
  | .dependentSibling => false
  | .independentSibling => false

/-- 第 68 条第 2 款：判断是否属于本法所称“烈士、因公牺牲军人、病故军人的遗属”。 -/
@[legal_model] def isBereavedRelative : RelativeKind → Bool
  | .spouse => true
  | .parentOrSupporter => true
  | .minorChild => true
  | .dependentAdultChild => true
  | .independentAdultChild => true
  | .dependentSibling => true
  | .independentSibling => false

@[legal_source] def sourceArt68p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_075", "2021-08-01", 68, "1"⟩
  quotation := "本法所称军人家属，是指军人的配偶、父母（扶养人）、未成年子女、不能独立生活的成年子女。"

@[legal_source] def sourceArt68p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_075", "2021-08-01", 68, "2"⟩
  quotation := "本法所称烈士、因公牺牲军人、病故军人的遗属，是指烈士、因公牺牲军人、病故军人的配偶、父母（扶养人）、子女，以及由其承担抚养义务的兄弟姐妹。"

@[legal_model] def art68RelativeBinding :
    LegalModel ((RelativeKind → Bool) × (RelativeKind → Bool)) :=
  ⟨{ source := sourceArt68p1
     methods := [.literal, .systematic]
     conclusion := "第 68 条两款对‘军人家属’与‘遗属’采用不同的封闭列举：遗属比军人家属多涵盖能独立生活的成年子女以及由其承担抚养义务的兄弟姐妹。"
     scopeNote := "严格限定于《军人地位和权益保障法》第 68 条定义作用域，不得直接套用于《民法典》或《退役军人保障法》。"
     supporting := [⟨sourceArt68p2, .relatedProvision, "第 68 条第 2 款界定烈士、因公牺牲军人、病故军人遗属范围。"⟩]
     externalFacts := ["亲属关系类型、子女是否成年及能否独立生活、兄弟姐妹是否由军人承担抚养义务。"] },
   (isMilitaryFamilyMember, isBereavedRelative)⟩

/-- 第 68 条第 1 款军人家属明列集合。 -/
@[legal_model] def art68p1FamilyScope : LegalModel (List RelativeKind) :=
  ⟨{ source := sourceArt68p1
     methods := [.literal]
     conclusion := "第 68 条第 1 款封闭列举军人家属为配偶、父母（扶养人）、未成年子女、不能独立生活的成年子女四类。"
     scopeNote := "仅适用于本法所称军人家属。" },
   [.spouse, .parentOrSupporter, .minorChild, .dependentAdultChild]⟩

/-- 第 68 条第 1 款军人家属明列词项映射。 -/
@[legal_model] def art68p1FamilyMapping : LegalModel.EnumerationMapping art68p1FamilyScope :=
  { entries := [
      ("配偶", [.spouse]),
      ("父母（扶养人）", [.parentOrSupporter]),
      ("未成年子女", [.minorChild]),
      ("不能独立生活的成年子女", [.dependentAdultChild])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 68 条第 2 款三类遗属明列集合。 -/
@[legal_model] def art68p2BereavedScope : LegalModel (List RelativeKind) :=
  ⟨{ source := sourceArt68p2
     methods := [.literal]
     conclusion := "第 68 条第 2 款封闭列举遗属为配偶、父母（扶养人）、子女（不限年龄与独立生活能力）以及由其承担抚养义务的兄弟姐妹。"
     scopeNote := "仅适用于本法所称烈士、因公牺牲军人、病故军人的遗属。" },
   [.spouse, .parentOrSupporter, .minorChild, .dependentAdultChild, .independentAdultChild, .dependentSibling]⟩

/-- 第 68 条第 2 款三类遗属明列词项映射（原文“子女”涵盖全部三类子女情形）。 -/
@[legal_model] def art68p2BereavedMapping : LegalModel.EnumerationMapping art68p2BereavedScope :=
  { entries := [
      ("配偶", [.spouse]),
      ("父母（扶养人）", [.parentOrSupporter]),
      ("子女", [.minorChild, .dependentAdultChild, .independentAdultChild]),
      ("由其承担抚养义务的兄弟姐妹", [.dependentSibling])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 68 条包含关系定理：凡属军人家属范围的亲属类别，均落入遗属范围。 -/
theorem art68_family_implies_bereaved (k : RelativeKind) :
    isMilitaryFamilyMember k = true → isBereavedRelative k = true := by
  cases k <;> decide

/-- 第 68 条法定外延不对称定理：能独立生活的成年子女与由其承担抚养义务的兄弟姐妹，不属于军人家属但属于遗属；非由其承担抚养义务的兄弟姐妹两类均不纳入。 -/
theorem art68_family_vs_bereaved_asymmetry :
    isMilitaryFamilyMember .independentAdultChild = false ∧
    isBereavedRelative .independentAdultChild = true ∧
    isMilitaryFamilyMember .dependentSibling = false ∧
    isBereavedRelative .dependentSibling = true ∧
    isMilitaryFamilyMember .independentSibling = false ∧
    isBereavedRelative .independentSibling = false := by
  decide

/-! ## 三、荣誉终身享有与撤销双重法定门槛（第 32 条第 2 款） -/

/-- 第 32 条第 2 款：军人获得的荣誉由其终身享有，非因法定事由、非经法定程序不得撤销。
返回 `.established` 表示两项法定撤销前提均已查明；任一被否定则撤销被禁止（`.negated`）；
任一未查明且另一未被否定则保持 `.undetermined`。 -/
@[legal_model] def honorRevocationPermitted
    (statutoryGround statutoryProcedure : FactStatus) : FactStatus :=
  FactStatus.all [statutoryGround, statutoryProcedure]

@[legal_source] def sourceArt32p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_075", "2021-08-01", 32, "2"⟩
  quotation := "军人获得的荣誉由其终身享有，非因法定事由、非经法定程序不得撤销。"

@[legal_model] def art32p2Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := sourceArt32p2
     methods := [.literal]
     conclusion := "撤销军人荣誉须同时具备法定事由与法定程序两项合取要件，缺一不得撤销。"
     scopeNote := "仅刻画撤销荣誉的实质与程序双门控，不判断具体军事法规中何种情形构成法定事由或法定程序。"
     externalFacts := ["是否存在法定撤销事由及是否已履行法定撤销程序。"] },
   honorRevocationPermitted⟩

/-- 第 32 条第 2 款充要定理：撤销军人荣誉的前提成立，当且仅当法定事由与法定程序均已查明。 -/
theorem art32p2_revocation_permitted_iff (ground proc : FactStatus) :
    honorRevocationPermitted ground proc = .established ↔
      ground = .established ∧ proc = .established := by
  cases ground <;> cases proc <;> decide

/-- 第 32 条第 2 款任一要件缺失禁止定理：无法定事由或未经法定程序时，均禁止撤销荣誉（恒为 `.negated`）。 -/
theorem art32p2_missing_ground_or_procedure_prohibited (f : FactStatus) :
    honorRevocationPermitted .negated f = .negated ∧
    honorRevocationPermitted f .negated = .negated := by
  cases f <;> decide

/-! ## 四、待遇保障法定分轨：薪酬双轨、休假补偿、配偶探亲与随军落户（第 34、38、42 条） -/

/-- 第 34 条第 1 款规定的两类军人生活待遇制度。 -/
@[legal_model, legal_non_action] inductive PayRegime where
  /-- 工资制度（军官和军士）。 -/
  | salarySystem
  /-- 供给制生活待遇制度（义务兵）。 -/
  | supplyLivingSystem
  deriving DecidableEq, Repr

/-- 第 34 条第 1 款：军官和军士实行工资制度，义务兵实行供给制生活待遇制度。 -/
@[legal_model] def payRegimeForRank : RankCategory → PayRegime
  | .officer => .salarySystem
  | .nonCommissionedOfficer => .salarySystem
  | .conscript => .supplyLivingSystem

@[legal_source] def sourceArt34p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_075", "2021-08-01", 34, "1"⟩
  quotation := "国家建立相对独立、特色鲜明、具有比较优势的军人工资待遇制度。军官和军士实行工资制度，义务兵实行供给制生活待遇制度。军人享受个人所得税优惠政策。"

@[legal_model] def art34p1Binding : LegalModel (RankCategory → PayRegime) :=
  ⟨{ source := sourceArt34p1
     methods := [.literal]
     conclusion := "军官与军士适用工资制度，义务兵适用供给制生活待遇制度，二者依职级严格分轨。"
     scopeNote := "仅刻画薪酬体制分类，不涉及中央军委另行规定的具体工资标准与调整办法。" },
   payRegimeForRank⟩

/-- 第 34 条第 1 款薪酬体制明列集合。 -/
@[legal_model] def payRegimeScope : LegalModel (List PayRegime) :=
  ⟨{ source := sourceArt34p1
     methods := [.literal]
     conclusion := "第 34 条第 1 款明列工资制度与供给制生活待遇制度两类待遇体制。"
     scopeNote := "不涵盖个税优惠及具体津贴补贴结构。" },
   [.salarySystem, .supplyLivingSystem]⟩

/-- 第 34 条第 1 款薪酬体制明列词项映射。 -/
@[legal_model] def payRegimeMapping : LegalModel.EnumerationMapping payRegimeScope :=
  { entries := [("工资制度", [.salarySystem]), ("供给制生活待遇制度", [.supplyLivingSystem])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 34 条第 1 款双轨充要定理：实行供给制生活待遇制度当且仅当职级为义务兵。 -/
theorem art34p1_supply_system_iff_conscript (r : RankCategory) :
    payRegimeForRank r = .supplyLivingSystem ↔ r = .conscript := by
  cases r <;> decide

/-- 第 38 条第 1 款：对确因工作需要未休假或者未休满假的军人，给予经济补偿。 -/
@[legal_model] def unusedLeaveCompensationEligible
    (dueToWorkNeed leaveUntaken leaveIncomplete : FactStatus) : FactStatus :=
  FactStatus.and dueToWorkNeed (FactStatus.or leaveUntaken leaveIncomplete)

/-- 第 38 条第 2 款：军人配偶已依法享受探亲假，所在单位因该假在假期内或返岗后辞退、解聘或解除劳动关系是否被法定禁止。 -/
@[legal_model] def spouseVisitDismissalProhibited
    (spouseTookLawfulVisitLeave terminatedForVisitLeave : FactStatus) : FactStatus :=
  FactStatus.all [spouseTookLawfulVisitLeave, terminatedForVisitLeave]

/-- 第 38 条第 2 款：探亲路费由军人所在部队保障的亲属范围（仅限配偶、未成年子女、不能独立生活的成年子女，不含父母）。 -/
@[legal_model] def visitTravelExpenseRelativeEligible : RelativeKind → Bool
  | .spouse => true
  | .minorChild => true
  | .dependentAdultChild => true
  | .parentOrSupporter => false
  | .independentAdultChild => false
  | .dependentSibling => false
  | .independentSibling => false

/-- 第 38 条第 2 款：符合规定条件的上述三类亲属的探亲路费由军人所在部队保障。 -/
@[legal_model] def visitTravelExpenseCovered
    (rel : RelativeKind) (meetsConditions : FactStatus) : FactStatus :=
  FactStatus.and (FactStatus.ofBool (visitTravelExpenseRelativeEligible rel)) meetsConditions

@[legal_source] def sourceArt38p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_075", "2021-08-01", 38, "1"⟩
  quotation := "军人享有年休假、探亲假等休息休假的权利。对确因工作需要未休假或者未休满假的，给予经济补偿。"

@[legal_source] def sourceArt38p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_075", "2021-08-01", 38, "2"⟩
  quotation := "军人配偶、子女与军人两地分居的，可以前往军人所在部队探亲。军人配偶前往部队探亲的，其所在单位应当按照规定安排假期并保障相应的薪酬待遇，不得因其享受探亲假期而辞退、解聘或者解除劳动关系。符合规定条件的军人配偶、未成年子女和不能独立生活的成年子女的探亲路费，由军人所在部队保障。"

@[legal_model] def art38LeaveAndVisitBinding :
    LegalModel ((FactStatus → FactStatus → FactStatus → FactStatus) ×
      (FactStatus → FactStatus → FactStatus) ×
      (RelativeKind → FactStatus → FactStatus)) :=
  ⟨{ source := sourceArt38p1
     methods := [.literal, .systematic]
     conclusion := "第 38 条第 1 款以“确因工作需要”且“未休假或未休满假”作为经济补偿触发前提；第 2 款禁止用人单位因配偶探亲假辞退/解聘/解除劳动关系，并将部队探亲路费保障限定于符合规定条件的配偶、未成年子女和不能独立生活的成年子女。"
     scopeNote := "不包含因个人原因放弃休假或用人单位依《劳动合同法》其他法定事由解除劳动合同的情形。"
     supporting := [⟨sourceArt38p2, .relatedProvision, "第 38 条第 2 款规定配偶探亲假劳动保护与部队探亲路费保障主体。"⟩]
     externalFacts := ["未休假或未休满假是否确因工作需要、配偶是否已依法享受探亲假、解除是否因该假所致、亲属是否符合探亲路费规定条件。"] },
   (unusedLeaveCompensationEligible, spouseVisitDismissalProhibited, visitTravelExpenseCovered)⟩

/-- 第 38 条第 1 款经济补偿充要定理：触发未休假经济补偿，当且仅当确因工作需要且（未休假或未休满假）。 -/
theorem art38p1_compensation_iff (work untaken incomplete : FactStatus) :
    unusedLeaveCompensationEligible work untaken incomplete = .established ↔
      work = .established ∧ (untaken = .established ∨ incomplete = .established) := by
  cases work <;> cases untaken <;> cases incomplete <;> decide

/-- 第 38 条第 2 款配偶探亲假劳动保护充要定理：用人单位辞退、解聘或解除劳动关系被法定禁止，当且仅当配偶已依法享受探亲假且系因享受探亲假期而被解除。 -/
theorem art38p2_spouse_visit_dismissal_prohibited_iff (tookLeave forLeave : FactStatus) :
    spouseVisitDismissalProhibited tookLeave forLeave = .established ↔
      tookLeave = .established ∧ forLeave = .established := by
  cases tookLeave <;> cases forLeave <;> decide

/-- 第 38 条第 2 款 vs 第 68 条第 1 款主体差异定理：父母（扶养人）属于第 68 条第 1 款军人家属，但不在第 38 条第 2 款部队探亲路费明列主体范围内。 -/
theorem art38p2_parent_excluded_from_visit_travel_expense (cond : FactStatus) :
    isMilitaryFamilyMember .parentOrSupporter = true ∧
    visitTravelExpenseCovered .parentOrSupporter cond = .negated := by
  cases cond <;> decide

/-- 第 42 条第 1 款：配偶、未成年子女、不能独立生活的成年子女办理随军落户的职级与条件门槛。
军官不设额外职级前置条件；军士须符合规定条件；义务兵不在本款随军落户明列范围内。 -/
@[legal_model] def accompanyHukouEligible
    (rank : RankCategory) (rel : RelativeKind) (ncoMeetsConditions : FactStatus) : FactStatus :=
  let relOk := FactStatus.ofBool (visitTravelExpenseRelativeEligible rel)
  let rankOk : FactStatus :=
    match rank with
    | .officer => .established
    | .nonCommissionedOfficer => ncoMeetsConditions
    | .conscript => .negated
  FactStatus.and rankOk relOk

/-- 第 42 条第 1 款后段：符合规定条件的军人父母可按规定办理随子女落户。 -/
@[legal_model] def parentFollowChildHukouEligible
    (rel : RelativeKind) (meetsConditions : FactStatus) : FactStatus :=
  match rel with
  | .parentOrSupporter => meetsConditions
  | _ => .negated

@[legal_source] def sourceArt42p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_075", "2021-08-01", 42, "1"⟩
  quotation := "军官和符合规定条件的军士，其配偶、未成年子女和不能独立生活的成年子女可以办理随军落户；符合规定条件的军人父母可以按照规定办理随子女落户。夫妻双方均为军人的，其子女可以选择父母中的一方随军落户。"

@[legal_model] def art42p1Binding :
    LegalModel ((RankCategory → RelativeKind → FactStatus → FactStatus) ×
      (RelativeKind → FactStatus → FactStatus)) :=
  ⟨{ source := sourceArt42p1
     methods := [.literal]
     conclusion := "随军落户按职级分层：军官无附加条件门槛，军士须符合规定条件，义务兵未列入本款配偶及子女随军落户范围；军人父母须符合规定条件另行按随子女落户办理。"
     scopeNote := "仅建模第 42 条第 1 款主体与职级资格，不替代国务院与中央军委具体落户细则及第 2 款驻地变动随迁规则。"
     externalFacts := ["军士是否符合随军落户规定条件、军人父母是否符合随子女落户规定条件。"] },
   (accompanyHukouEligible, parentFollowChildHukouEligible)⟩

/-- 第 42 条第 1 款随军落户充要定理：配偶及法定子女可办理随军落户，当且仅当系军官或符合规定条件的军士。 -/
theorem art42p1_accompany_hukou_iff (r : RankCategory) (rel : RelativeKind) (cond : FactStatus) :
    accompanyHukouEligible r rel cond = .established ↔
      (r = .officer ∨ (r = .nonCommissionedOfficer ∧ cond = .established)) ∧
      (rel = .spouse ∨ rel = .minorChild ∨ rel = .dependentAdultChild) := by
  cases r <;> cases rel <;> cases cond <;> decide

/-- 第 42 条第 1 款义务兵排除定理：义务兵不适用本款配偶及子女随军落户（恒为 `.negated`）。 -/
theorem art42p1_conscript_excluded (rel : RelativeKind) (cond : FactStatus) :
    accompanyHukouEligible .conscript rel cond = .negated := by
  cases rel <;> cases cond <;> decide

/-- 第 42 条第 1 款父母随子女落户充要定理：仅军人父母（扶养人）且符合规定条件时可依本款后段办理随子女落户。 -/
theorem art42p1_parent_follow_child_hukou_iff (rel : RelativeKind) (cond : FactStatus) :
    parentFollowChildHukouEligible rel cond = .established ↔
      rel = .parentOrSupporter ∧ cond = .established := by
  cases rel <;> cases cond <;> decide

/-! ## 五、抚恤优待差异化门槛：死亡抚恤、住房两层优待、就业安置与交通三轨优待（第 48、50、52、53、57 条） -/

/-- 第 48 条规定的军人死亡抚恤三类法定情形。 -/
@[legal_model, legal_non_action] inductive DeathPensionCategory where
  /-- 评定为烈士（第 48 条第 2 款）。 -/
  | martyr
  /-- 因公牺牲（第 48 条第 3 款）。 -/
  | diedInLineOfDuty
  /-- 病故（第 48 条第 3 款）。 -/
  | diedOfIllness
  deriving DecidableEq, Repr

/-- 第 48 条第 2、3 款对应的死亡抚恤法定待遇结构。 -/
@[legal_model] structure DeathPensionSpec where
  /-- 是否颁发烈士证书。 -/
  martyrCertificate : Bool
  /-- 是否颁发因公牺牲/病故军人遗属证书。 -/
  generalBereavedCertificate : Bool
  /-- 是否享受规定的烈士褒扬金（仅烈士遗属专属）。 -/
  martyrCommendationGrant : Bool
  /-- 是否享受规定的抚恤金和其他待遇。 -/
  pensionAndOtherBenefits : Bool
  deriving DecidableEq, Repr

/-- 第 48 条第 2、3 款死亡抚恤待遇映射。 -/
@[legal_model] def deathPensionFor : DeathPensionCategory → DeathPensionSpec
  | .martyr =>
      { martyrCertificate := true
        generalBereavedCertificate := false
        martyrCommendationGrant := true
        pensionAndOtherBenefits := true }
  | .diedInLineOfDuty | .diedOfIllness =>
      { martyrCertificate := false
        generalBereavedCertificate := true
        martyrCommendationGrant := false
        pensionAndOtherBenefits := true }

@[legal_source] def sourceArt48p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_075", "2021-08-01", 48, "2"⟩
  quotation := "军人死亡后被评定为烈士的，国家向烈士遗属颁发烈士证书，保障烈士遗属享受规定的烈士褒扬金、抚恤金和其他待遇。"

@[legal_source] def sourceArt48p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_075", "2021-08-01", 48, "3"⟩
  quotation := "军人因公牺牲、病故的，国家向其遗属颁发证书，保障其遗属享受规定的抚恤金和其他待遇。"

@[legal_model] def art48Binding : LegalModel (DeathPensionCategory → DeathPensionSpec) :=
  ⟨{ source := sourceArt48p2
     methods := [.literal, .systematic]
     conclusion := "三类死亡抚恤对象均享受抚恤金和其他待遇，但烈士证书与烈士褒扬金仅由烈士遗属专属享有。"
     scopeNote := "仅刻画第 48 条第 2、3 款法定待遇构成差异，具体金额标准依《军人抚恤优待条例》确定。"
     supporting := [⟨sourceArt48p3, .relatedProvision, "第 48 条第 3 款规定因公牺牲、病故军人遗属的证书与抚恤金待遇。"⟩] },
   deathPensionFor⟩

/-- 第 48 条死亡抚恤三类法定情形明列集合。 -/
@[legal_model] def deathPensionCategoryScope : LegalModel (List DeathPensionCategory) :=
  ⟨{ source := sourceArt48p2
     methods := [.literal, .systematic]
     conclusion := "第 48 条第 2、3 款明列烈士、因公牺牲、病故三类军人死亡抚恤情形。"
     scopeNote := "不涵盖非因公、非病故或未评定烈士的其他死亡情形认定。"
     supporting := [⟨sourceArt48p3, .relatedProvision, "第 48 条第 3 款明列因公牺牲、病故两类情形。"⟩] },
   [.martyr, .diedInLineOfDuty, .diedOfIllness]⟩

/-- 第 48 条死亡抚恤三类情形明列词项映射。 -/
@[legal_model] def deathPensionCategoryMapping :
    LegalModel.EnumerationMapping deathPensionCategoryScope :=
  { entries := [("烈士", [.martyr]), ("因公牺牲", [.diedInLineOfDuty]), ("病故", [.diedOfIllness])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 48 条烈士褒扬金专属定理：享受烈士褒扬金且颁发烈士证书，当且仅当被评定为烈士；三类均享受抚恤金和其他待遇。 -/
theorem art48_martyr_commendation_exclusive (c : DeathPensionCategory) :
    ((deathPensionFor c).martyrCommendationGrant = true ↔ c = .martyr) ∧
    ((deathPensionFor c).martyrCertificate = true ↔ c = .martyr) ∧
    (deathPensionFor c).pensionAndOtherBenefits = true := by
  cases c <;> decide

/-- 本法第 50、52、57、60、61 条优待与救济主体分类。 -/
@[legal_model, legal_non_action] inductive PreferentialSubject where
  /-- 现役军人（第 2、69 条）。 -/
  | servicemember
  /-- 残疾军人（第 49、57 条）。 -/
  | disabledServicemember
  /-- 军人家属（第 68 条第 1 款）。 -/
  | militaryFamily
  /-- 烈士遗属（第 68 条第 2 款）。 -/
  | bereavedMartyr
  /-- 因公牺牲军人遗属（第 68 条第 2 款）。 -/
  | bereavedLineOfDuty
  /-- 病故军人遗属（第 68 条第 2 款）。 -/
  | bereavedIllness
  deriving DecidableEq, Repr

/-- 第 50 条第 2、3 款住房优待两层结果。 -/
@[legal_model] structure HousingPreferentialResult where
  /-- 第 50 条第 2 款：当地人民政府优先解决。 -/
  priorityResolution : FactStatus
  /-- 第 50 条第 3 款：当地人民政府给予优惠（仅三类遗属）。 -/
  preferentialDiscount : FactStatus
  deriving DecidableEq, Repr

/-- 第 50 条第 2、3 款：军人家属与三类遗属在“符合规定条件申请保障性住房”或“居住农村且住房困难”时获优先解决；
仅三类遗属符合前款情形时，进一步获得当地人民政府给予优惠。 -/
@[legal_model] def art50HousingPreferential
    (subj : PreferentialSubject)
    (eligibleAffordableHousing ruralHousingDifficulty : FactStatus) : HousingPreferentialResult :=
  let needCondition := FactStatus.or eligibleAffordableHousing ruralHousingDifficulty
  let eligibleForPriority : Bool :=
    match subj with
    | .militaryFamily | .bereavedMartyr | .bereavedLineOfDuty | .bereavedIllness => true
    | .servicemember | .disabledServicemember => false
  let eligibleForDiscount : Bool :=
    match subj with
    | .bereavedMartyr | .bereavedLineOfDuty | .bereavedIllness => true
    | .servicemember | .disabledServicemember | .militaryFamily => false
  { priorityResolution := FactStatus.and (FactStatus.ofBool eligibleForPriority) needCondition
    preferentialDiscount := FactStatus.and (FactStatus.ofBool eligibleForDiscount) needCondition }

@[legal_source] def sourceArt50p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_075", "2021-08-01", 50, "2"⟩
  quotation := "军人家属和烈士、因公牺牲军人、病故军人的遗属，符合规定条件申请保障性住房的，或者居住农村且住房困难的，由当地人民政府优先解决。"

@[legal_source] def sourceArt50p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_075", "2021-08-01", 50, "3"⟩
  quotation := "烈士、因公牺牲军人、病故军人的遗属符合前款规定情形的，当地人民政府给予优惠。"

@[legal_model] def art50Binding :
    LegalModel (PreferentialSubject → FactStatus → FactStatus → HousingPreferentialResult) :=
  ⟨{ source := sourceArt50p2
     methods := [.literal, .systematic]
     conclusion := "第 50 条第 2 款将住房优先解决授予军人家属与三类遗属，第 3 款将叠加优惠限定于三类遗属。"
     scopeNote := "仅针对第 50 条第 2、3 款地方政府住房优待；军人本人公寓住房与安置住房另由第 35 条调整。"
     supporting := [⟨sourceArt50p3, .relatedProvision, "第 50 条第 3 款限定仅三类遗属叠加享有当地人民政府优惠。"⟩]
     externalFacts := ["是否符合申请保障性住房规定条件，或是否居住农村且存在住房困难。"] },
   art50HousingPreferential⟩

/-- 第 50 条两层住房优待分流定理：军人家属满足住房困难条件时仅获优先解决，不触发第 3 款叠加优惠；三类遗属同时触发优先解决与优惠。 -/
theorem art50_family_vs_bereaved_housing_split (aff rural : FactStatus) :
    (art50HousingPreferential .militaryFamily aff rural).preferentialDiscount = .negated ∧
    ((aff = .established ∨ rural = .established) →
      (art50HousingPreferential .militaryFamily aff rural).priorityResolution = .established ∧
      (art50HousingPreferential .bereavedMartyr aff rural).preferentialDiscount = .established ∧
      (art50HousingPreferential .bereavedLineOfDuty aff rural).preferentialDiscount = .established ∧
      (art50HousingPreferential .bereavedIllness aff rural).preferentialDiscount = .established) := by
  cases aff <;> cases rural <;> decide

/-- 第 52 条第 2 款军人配偶随军前原工作单位类别。 -/
@[legal_model, legal_non_action] inductive PriorWorkplaceKind where
  /-- 随军前在机关或者事业单位工作。 -/
  | stateOrganOrInstitution
  /-- 在其他单位工作或者无工作单位。 -/
  | otherEmployerOrUnemployed
  deriving DecidableEq, Repr

/-- 第 52 条第 2 款安置地人民政府对随军军人配偶的法定就业安置路径。 -/
@[legal_model, legal_non_action] inductive SpousePlacementTrack where
  /-- 按照有关规定安排到相应的工作单位。 -/
  | assignCorrespondingUnit
  /-- 提供就业指导和就业培训，优先协助就业。 -/
  | guidanceTrainingAndPriorityAssist
  deriving DecidableEq, Repr

/-- 第 52 条第 2 款前段：依军人配偶随军前工作单位确定安置地人民政府的就业安置路径。 -/
@[legal_model] def art52SpousePlacement : PriorWorkplaceKind → SpousePlacementTrack
  | .stateOrganOrInstitution => .assignCorrespondingUnit
  | .otherEmployerOrUnemployed => .guidanceTrainingAndPriorityAssist

/-- 第 52 条第 2 款末句：当地人民政府“应当优先安排就业”的法定主体门槛。
按原文忠实建模：明列主体为“烈士、因公牺牲军人的遗属”和“符合规定条件的军人配偶”，
未列入病故军人的遗属。 -/
@[legal_model] def art52PriorityEmploymentEligible
    (subj : PreferentialSubject) (spouseMeetsConditions : FactStatus) : FactStatus :=
  match subj with
  | .bereavedMartyr | .bereavedLineOfDuty => .established
  | .militaryFamily => spouseMeetsConditions
  | .bereavedIllness | .servicemember | .disabledServicemember => .negated

@[legal_source] def sourceArt52p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_075", "2021-08-01", 52, "2"⟩
  quotation := "军人配偶随军前在机关或者事业单位工作的，由安置地人民政府按照有关规定安排到相应的工作单位；在其他单位工作或者无工作单位的，由安置地人民政府提供就业指导和就业培训，优先协助就业。烈士、因公牺牲军人的遗属和符合规定条件的军人配偶，当地人民政府应当优先安排就业。"

@[legal_model] def art52p2Binding :
    LegalModel ((PriorWorkplaceKind → SpousePlacementTrack) ×
      (PreferentialSubject → FactStatus → FactStatus)) :=
  ⟨{ source := sourceArt52p2
     methods := [.literal]
     conclusion := "第 52 条第 2 款区分原机关/事业单位配偶（安排至相应单位）与其他/无单位配偶（指导培训并优先协助就业），且末句将“应当优先安排就业”明列授予烈士、因公牺牲军人遗属及符合规定条件的军人配偶，未列入病故军人遗属。"
     scopeNote := "对于 `militaryFamily` 分支，仅针对其中的军人配偶适用；病故军人遗属未列入末句属原文实有差异，不擅自补齐。"
     externalFacts := ["军人配偶随军前工作单位性质、军人配偶是否符合优先安排就业的规定条件。"] },
   (art52SpousePlacement, art52PriorityEmploymentEligible)⟩

/-- 第 52 条第 2 款原工作单位类别明列集合。 -/
@[legal_model] def priorWorkplaceScope : LegalModel (List PriorWorkplaceKind) :=
  ⟨{ source := sourceArt52p2
     methods := [.literal]
     conclusion := "第 52 条第 2 款明列两类随军前工作背景。"
     scopeNote := "仅适用于随军军人配偶就业安置。" },
   [.stateOrganOrInstitution, .otherEmployerOrUnemployed]⟩

/-- 第 52 条第 2 款原工作单位明列词项映射。 -/
@[legal_model] def priorWorkplaceMapping : LegalModel.EnumerationMapping priorWorkplaceScope :=
  { entries := [
      ("机关或者事业单位", [.stateOrganOrInstitution]),
      ("在其他单位工作或者无工作单位", [.otherEmployerOrUnemployed])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 52 条第 2 款配偶安置路径明列集合。 -/
@[legal_model] def spousePlacementScope : LegalModel (List SpousePlacementTrack) :=
  ⟨{ source := sourceArt52p2
     methods := [.literal]
     conclusion := "第 52 条第 2 款明列两类随军军人配偶就业安置路径。"
     scopeNote := "不替代具体安置细则与编制核定。" },
   [.assignCorrespondingUnit, .guidanceTrainingAndPriorityAssist]⟩

/-- 第 52 条第 2 款配偶安置路径明列词项映射。 -/
@[legal_model] def spousePlacementMapping : LegalModel.EnumerationMapping spousePlacementScope :=
  { entries := [
      ("安排到相应的工作单位", [.assignCorrespondingUnit]),
      ("提供就业指导和就业培训，优先协助就业", [.guidanceTrainingAndPriorityAssist])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 52 条第 2 款配偶安置路径分流充要定理：安置地人民政府安排到相应工作单位，当且仅当配偶随军前在机关或者事业单位工作。 -/
theorem art52p2_spouse_placement_iff (w : PriorWorkplaceKind) :
    art52SpousePlacement w = .assignCorrespondingUnit ↔ w = .stateOrganOrInstitution := by
  cases w <;> decide

/-- 第 52 条第 2 款遗属口径差异定理（反隐藏冲突显性证明）：
与第 50 条三类遗属并列享有住房优先及优惠不同，第 52 条第 2 款“应当优先安排就业”明列覆盖烈士与因公牺牲军人遗属，
但未列入病故军人遗属（`.negated`）。 -/
theorem art52p2_bereaved_illness_omission_vs_art50 (cond : FactStatus) :
    art52PriorityEmploymentEligible .bereavedMartyr cond = .established ∧
    art52PriorityEmploymentEligible .bereavedLineOfDuty cond = .established ∧
    art52PriorityEmploymentEligible .bereavedIllness cond = .negated ∧
    (art50HousingPreferential .bereavedIllness .established .negated).preferentialDiscount = .established := by
  cases cond <;> decide

/-- 第 53 条用人单位企业所有制分类。 -/
@[legal_model, legal_non_action] inductive EnterpriseKind where
  /-- 国有企业。 -/
  | stateOwned
  /-- 民营企业。 -/
  | privateEnterprise
  deriving DecidableEq, Repr

/-- 第 53 条新招录职工时按适当比例聘用随军家属的规范强度等级。 -/
@[legal_model, legal_non_action] inductive HiringObligationLevel where
  /-- 法定义务（“应当”）。 -/
  | mandatory
  /-- 鼓励性权限（“可以”）。 -/
  | permissive
  /-- 不具备条件时不适用本条“有条件的民营企业”条款。 -/
  | notApplicable
  deriving DecidableEq, Repr

attribute [legal_auxiliary "不具备条件的民营企业不在第53条‘有条件的民营企业’聘用条款范围内，用作条件边界状态"]
  HiringObligationLevel.notApplicable

/-- 第 53 条：国有企业新招录职工时应当按适当比例聘用随军家属；有条件的民营企业可以按适当比例聘用随军家属。 -/
@[legal_model] def art53HiringObligation
    (kind : EnterpriseKind) (privateQualified : Option Bool) : Option HiringObligationLevel :=
  match kind with
  | .stateOwned => some .mandatory
  | .privateEnterprise =>
      match privateQualified with
      | some true => some .permissive
      | some false => some .notApplicable
      | none => none

@[legal_source] def sourceArt53p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_075", "2021-08-01", 53, "1"⟩
  quotation := "国家鼓励有用工需求的用人单位优先安排随军家属就业。国有企业在新招录职工时，应当按照用工需求的适当比例聘用随军家属；有条件的民营企业在新招录职工时，可以按照用工需求的适当比例聘用随军家属。"

@[legal_model] def art53Binding :
    LegalModel (EnterpriseKind → Option Bool → Option HiringObligationLevel) :=
  ⟨{ source := sourceArt53p1
     methods := [.literal]
     conclusion := "第 53 条对国有企业设定‘应当’的法定义务，对民营企业设定‘有条件的’前置门槛及‘可以’的鼓励性权限。"
     scopeNote := "仅刻画新招录职工时的义务强度分流，“适当比例”与民营企业是否“有条件”属外部事实。"
     externalFacts := ["民营企业是否具备聘用随军家属的条件。"] },
   art53HiringObligation⟩

/-- 第 53 条企业类别明列集合。 -/
@[legal_model] def enterpriseKindScope : LegalModel (List EnterpriseKind) :=
  ⟨{ source := sourceArt53p1
     methods := [.literal]
     conclusion := "第 53 条明列国有企业与民营企业两类新招录聘用主体。"
     scopeNote := "仅针对第 53 条后句的企业新招录规则。" },
   [.stateOwned, .privateEnterprise]⟩

/-- 第 53 条企业类别明列词项映射。 -/
@[legal_model] def enterpriseKindMapping : LegalModel.EnumerationMapping enterpriseKindScope :=
  { entries := [("国有企业", [.stateOwned]), ("民营企业", [.privateEnterprise])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 53 条规范强度明列集合。 -/
@[legal_model] def hiringObligationScope : LegalModel (List HiringObligationLevel) :=
  ⟨{ source := sourceArt53p1
     methods := [.literal]
     conclusion := "第 53 条明列‘应当’与‘可以’两种规范强度。"
     scopeNote := "不具备条件的民营企业不在鼓励条款范围内。" },
   [.mandatory, .permissive]⟩

/-- 第 53 条规范强度明列词项映射。 -/
@[legal_model] def hiringObligationMapping : LegalModel.EnumerationMapping hiringObligationScope :=
  { entries := [("应当", [.mandatory]), ("可以", [.permissive])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 53 条国企与民企强制性分流定理：国有企业无论 `privateQualified` 取值如何恒为法定义务（`some .mandatory`），而民营企业永不触发 `some .mandatory`。 -/
theorem art53_soe_mandatory_vs_private_non_mandatory (q : Option Bool) :
    art53HiringObligation .stateOwned q = some .mandatory ∧
    art53HiringObligation .privateEnterprise q ≠ some .mandatory := by
  cases q with
  | none => decide
  | some b => cases b <;> decide

/-- 第 57 条第 2 款交通优待三轨结果。 -/
@[legal_model] structure TransitPreferentialSpec where
  /-- 免费乘坐市内公共汽车、电车、轮渡和轨道交通工具（仅军人）。 -/
  freeCityPublicTransit : Bool
  /-- 乘坐境内火车、轮船、长途公共汽车、民航班机优先购票、优先乘车（船、机）（军人、三类遗属、随同出行家属）。 -/
  priorityLongDistanceBoarding : FactStatus
  /-- 票价优惠（仅残疾军人）。 -/
  fareDiscount : Bool
  deriving DecidableEq, Repr

/-- 第 57 条第 2 款：交通优待三轨主体严格分流。
`accompanyingEligibleHolder` 表示军人家属是否随同军人或三类遗属出行（仅对 `militaryFamily` 分支生效）。 -/
@[legal_model] def art57p2TransitPreferential
    (subj : PreferentialSubject) (accompanyingEligibleHolder : FactStatus) : TransitPreferentialSpec :=
  match subj with
  | .servicemember =>
      { freeCityPublicTransit := true
        priorityLongDistanceBoarding := .established
        fareDiscount := false }
  | .disabledServicemember =>
      { freeCityPublicTransit := true
        priorityLongDistanceBoarding := .established
        fareDiscount := true }
  | .bereavedMartyr | .bereavedLineOfDuty | .bereavedIllness =>
      { freeCityPublicTransit := false
        priorityLongDistanceBoarding := .established
        fareDiscount := false }
  | .militaryFamily =>
      { freeCityPublicTransit := false
        priorityLongDistanceBoarding := accompanyingEligibleHolder
        fareDiscount := false }

@[legal_source] def sourceArt57p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_075", "2021-08-01", 57, "1"⟩
  quotation := "军人、军人家属和烈士、因公牺牲军人、病故军人的遗属，享受参观游览公园、博物馆、纪念馆、展览馆、名胜古迹以及文化和旅游等方面的优先、优惠服务。"

@[legal_source] def sourceArt57p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_075", "2021-08-01", 57, "2"⟩
  quotation := "军人免费乘坐市内公共汽车、电车、轮渡和轨道交通工具。军人和烈士、因公牺牲军人、病故军人的遗属，以及与其随同出行的家属，乘坐境内运行的火车、轮船、长途公共汽车以及民航班机享受优先购票、优先乘车（船、机）等服务，残疾军人享受票价优惠。"

@[legal_model] def art57p2Binding :
    LegalModel (PreferentialSubject → FactStatus → TransitPreferentialSpec) :=
  ⟨{ source := sourceArt57p2
     methods := [.literal, .systematic]
     conclusion := "第 57 条第 2 款将交通优待严格分为三轨：市内公交免费仅限军人（含现役残疾军人）；境内长途客运优先购票乘车覆盖军人、三类遗属及随同出行家属（不含单独出行军人家属）；票价优惠仅限残疾军人。"
     scopeNote := "对于残疾军人本模块按现役残疾军人兼享军人市内免费交通建模；退役残疾军人是否适用市内免费交通由《退役军人保障法》及地方实施办法另行核验。"
     supporting := [⟨sourceArt57p1, .relatedProvision, "第 57 条第 1 款列出军人、军人家属和三类遗属全集，对照第 2 款限缩范围。"⟩]
     externalFacts := ["军人家属出行时是否与军人或三类遗属随同出行。"] },
   art57p2TransitPreferential⟩

/-- 第 57 条全部六类优待主体明列集合。 -/
@[legal_model] def preferentialSubjectScope : LegalModel (List PreferentialSubject) :=
  ⟨{ source := sourceArt57p1
     methods := [.literal, .systematic]
     conclusion := "第 57 条第 1、2 款共同明列军人、残疾军人、军人家属以及烈士、因公牺牲军人、病故军人遗属六类主体。"
     scopeNote := "覆盖本法第五、六章核心优待与救济主体。"
     supporting := [⟨sourceArt57p2, .relatedProvision, "第 57 条第 2 款另行明列残疾军人享受票价优惠。"⟩] },
   [.servicemember, .disabledServicemember, .militaryFamily, .bereavedMartyr, .bereavedLineOfDuty, .bereavedIllness]⟩

/-- 第 57 条六类优待主体明列词项映射。 -/
@[legal_model] def preferentialSubjectMapping :
    LegalModel.EnumerationMapping preferentialSubjectScope :=
  { entries := [
      ("军人", [.servicemember]),
      ("残疾军人", [.disabledServicemember]),
      ("军人家属", [.militaryFamily]),
      ("烈士", [.bereavedMartyr]),
      ("因公牺牲军人", [.bereavedLineOfDuty]),
      ("病故军人", [.bereavedIllness])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 57 条第 2 款交通三轨分流定理：
(1) 票价优惠仅限残疾军人；
(2) 军人家属单独出行（`accompanying = .negated`）不享市内免费交通亦不享长途优先乘车，随同出行时享长途优先乘车但不享市内免费交通。 -/
theorem art57p2_three_track_split (s : PreferentialSubject) (acc : FactStatus) :
    ((art57p2TransitPreferential s acc).fareDiscount = true ↔ s = .disabledServicemember) ∧
    (art57p2TransitPreferential .militaryFamily .negated).freeCityPublicTransit = false ∧
    (art57p2TransitPreferential .militaryFamily .negated).priorityLongDistanceBoarding = .negated ∧
    (art57p2TransitPreferential .militaryFamily .established).freeCityPublicTransit = false ∧
    (art57p2TransitPreferential .militaryFamily .established).priorityLongDistanceBoarding = .established := by
  cases s <;> cases acc <;> decide

/-! ## 六、司法优先、检察公益诉讼与法律责任并行（第 60、61、62、66、67 条） -/

/-- 第 60、61 条权益救济保障结果。 -/
@[legal_model] structure RightsRemedySpec where
  /-- 第 60 条：人民法院应当优先立案、审理和执行。 -/
  courtPriorityHandling : FactStatus
  /-- 第 60 条：人民检察院可以支持起诉（裁量权限）。 -/
  procuratorateMaySupportSuit : FactStatus
  /-- 第 61 条：维护合法权益遇到困难时，法律援助机构应当依法优先提供法律援助、司法机关应当依法优先提供司法救助。 -/
  priorityLegalAidAndJudicialRelief : FactStatus
  deriving DecidableEq, Repr

/-- 第 60、61 条：第 60 条诉讼待遇与第 61 条维权困难优先待遇分别判定。 -/
@[legal_model] def art60Art61RightsRemedy
    (subj : PreferentialSubject)
    (rightsInfringed lawsuitFiled difficultyDefending : FactStatus) : RightsRemedySpec :=
  let _ := subj
  let suitTriggered := FactStatus.all [rightsInfringed, lawsuitFiled]
  { courtPriorityHandling := suitTriggered
    procuratorateMaySupportSuit := suitTriggered
    priorityLegalAidAndJudicialRelief := difficultyDefending }

/-- 第 62 条：人民检察院提起民事/行政公益诉讼的三重合取实质要件。 -/
@[legal_model] def art62PublicInterestSuitEligible
    (infringesHonorReputationOrRights
     seriouslyAffectsDutyPerformance
     harmsSocialPublicInterest : FactStatus) : FactStatus :=
  FactStatus.all
    [infringesHonorReputationOrRights, seriouslyAffectsDutyPerformance, harmsSocialPublicInterest]

/-- 第 66 条：冒领或欺诈、伪造证明材料骗取荣誉、待遇、抚恤优待的取消与行政处罚触发。 -/
@[legal_model] def art66FraudRevocationAndPenalty
    (falseClaimOrFraudObtained : FactStatus) : FactStatus :=
  falseClaimOrFraudObtained

/-- 第 67 条：侵害军人合法权益造成财产损失或其他损害时的民事责任独立性（不因是否已受治安管理处罚或刑事追责而免除）。 -/
@[legal_model] def art67CivilLiabilityAttached
    (violatesLawAndCausesHarm : FactStatus)
    (_publicSecurityPenaltyImposed _criminalLiabilityPursued : FactStatus) : FactStatus :=
  violatesLawAndCausesHarm

@[legal_source] def sourceArt60p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_075", "2021-08-01", 60, "1"⟩
  quotation := "军人、军人家属和烈士、因公牺牲军人、病故军人遗属的合法权益受到侵害的，有权向有关国家机关和军队单位提出申诉、控告。负责受理的国家机关和军队单位，应当依法及时处理，不得推诿、拖延。依法向人民法院提起诉讼的，人民法院应当优先立案、审理和执行，人民检察院可以支持起诉。"

@[legal_source] def sourceArt61p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_075", "2021-08-01", 61, "1"⟩
  quotation := "军人、军人家属和烈士、因公牺牲军人、病故军人的遗属维护合法权益遇到困难的，法律援助机构应当依法优先提供法律援助，司法机关应当依法优先提供司法救助。"

@[legal_source] def sourceArt62p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_075", "2021-08-01", 62, "1"⟩
  quotation := "侵害军人荣誉、名誉和其他相关合法权益，严重影响军人有效履行职责使命，致使社会公共利益受到损害的，人民检察院可以根据民事诉讼法、行政诉讼法的相关规定提起公益诉讼。"

@[legal_source] def sourceArt66p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_075", "2021-08-01", 66, "1"⟩
  quotation := "冒领或者以欺诈、伪造证明材料等手段骗取本法规定的相关荣誉、待遇或者抚恤优待的，由有关部门予以取消，依法给予没收违法所得等行政处罚。"

@[legal_source] def sourceArt67p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_075", "2021-08-01", 67, "1"⟩
  quotation := "违反本法规定，侵害军人的合法权益，造成财产损失或者其他损害的，依法承担民事责任。"

@[legal_source] def sourceArt67p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_075", "2021-08-01", 67, "2"⟩
  quotation := "违反本法规定，构成违反治安管理行为的，依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。"

@[legal_model] def art60To67RemediesAndLiabilityBinding :
    LegalModel (
      (PreferentialSubject → FactStatus → FactStatus → FactStatus → RightsRemedySpec) ×
      (FactStatus → FactStatus → FactStatus → FactStatus) ×
      (FactStatus → FactStatus) ×
      (FactStatus → FactStatus → FactStatus → FactStatus)) :=
  ⟨{ source := sourceArt62p1
     methods := [.literal, .systematic]
     conclusion := "第 60、61 条保障军人、军人家属及三类遗属的司法优先、法律援助与司法救助；第 62 条对检察公益诉讼设定三重合取要件；第 66 条对骗取本法荣誉待遇抚恤优待设定取消与没收违法所得等行政处罚；第 67 条确立民行刑责任并行。"
     scopeNote := "仅刻画各项救济与责任的法定触发要件及民行刑独立性，不替代《民事诉讼法》《行政诉讼法》《治安管理处罚法》《刑法》的具体程序与量罚。"
     supporting := [
       ⟨sourceArt60p1, .relatedProvision, "第 60 条规定申诉控告、法院优先立案审理执行与检察院支持起诉。"⟩,
       ⟨sourceArt61p1, .relatedProvision, "第 61 条以维权遇到困难为优先条件，依法提供援助、救助的其他条件另行核定。"⟩,
       ⟨sourceArt66p1, .relatedProvision, "第 66 条规定骗取荣誉、待遇、抚恤优待的取消与行政处罚。"⟩,
       ⟨sourceArt67p1, .relatedProvision, "第 67 条第 1 款规定侵害军人合法权益造成损害的民事责任。"⟩,
       ⟨sourceArt67p2, .relatedProvision, "第 67 条第 2 款规定治安管理处罚与刑事责任。"⟩]
     externalFacts := ["合法权益是否受侵害、是否已提起诉讼、维权是否遇困难、是否严重影响履职及损害社会公共利益、是否存在冒领或欺诈骗取。"] },
   (art60Art61RightsRemedy, art62PublicInterestSuitEligible, art66FraudRevocationAndPenalty, art67CivilLiabilityAttached)⟩

/-- 第 62 条检察公益诉讼三重要件充要定理：人民检察院取得本条公益诉讼提起前提，当且仅当三项实质要件同时查明。 -/
theorem art62_public_interest_suit_iff (inf duty pub : FactStatus) :
    art62PublicInterestSuitEligible inf duty pub = .established ↔
      inf = .established ∧ duty = .established ∧ pub = .established := by
  cases inf <;> cases duty <;> cases pub <;> decide

/-- 第 62 条单一要件否定阻断定理：未损害社会公共利益或未严重影响履职时，不满足本条公益诉讼门槛（恒为 `.negated`）。 -/
theorem art62_missing_public_interest_or_duty_impact_negated (a b : FactStatus) :
    art62PublicInterestSuitEligible a b .negated = .negated ∧
    art62PublicInterestSuitEligible a .negated b = .negated := by
  cases a <;> cases b <;> decide

/-- 第 67 条民行刑责任并行定理：是否已给予治安管理处罚或追究刑事责任，不影响民事责任的成立判定。 -/
theorem art67_civil_independent_of_public_sanctions
    (harm p1 c1 p2 c2 : FactStatus) :
    art67CivilLiabilityAttached harm p1 c1 = art67CivilLiabilityAttached harm p2 c2 := by
  rfl

/-- 第 60 条司法优先与检察院支持起诉触发充要定理：依法起诉且权益受侵害时触发法院优先立案、审理、执行及检察院支持起诉前提。 -/
theorem art60_court_priority_and_procuratorate_iff
    (s : PreferentialSubject) (inf suit diff : FactStatus) :
    ((art60Art61RightsRemedy s inf suit diff).courtPriorityHandling = .established ↔
      inf = .established ∧ suit = .established) ∧
    ((art60Art61RightsRemedy s inf suit diff).procuratorateMaySupportSuit = .established ↔
      inf = .established ∧ suit = .established) := by
  cases s <;> cases inf <;> cases suit <;> cases diff <;> decide

/-- 第 61 条优先法律援助与司法救助触发充要定理：仅以维权遇到困难为优先条件。 -/
theorem art61_legal_aid_and_judicial_relief_iff
    (s : PreferentialSubject) (inf suit diff : FactStatus) :
    (art60Art61RightsRemedy s inf suit diff).priorityLegalAidAndJudicialRelief = .established ↔
      diff = .established := by
  rfl

/-- 第 61 条的优先条件保留维权困难的三值状态，与侵害认定和起诉状态无关。 -/
theorem art61_priority_independent_of_infringement_and_suit
    (s : PreferentialSubject) (inf suit diff : FactStatus) :
    (art60Art61RightsRemedy s inf suit diff).priorityLegalAidAndJudicialRelief = diff := by
  rfl

/-- 第 66 条骗取取消与处罚充要定理：存在冒领或欺诈伪造骗取行为且已查明时，触发取消与行政处罚前提。 -/
theorem art66_fraud_revocation_iff (fraud : FactStatus) :
    art66FraudRevocationAndPenalty fraud = .established ↔ fraud = .established := by
  cases fraud <;> decide

/-! ## 七、关键临界边界回归（匿名 example） -/

example :
    coveredActivePersonnel (some .pla) (some .officer) .established = .established ∧
    coveredActivePersonnel (some .armedPolice) (some .conscript) .established = .established ∧
    coveredActivePersonnel (some .pla) (some .officer) .negated = .negated ∧
    coveredActivePersonnel none (some .officer) .established = .undetermined ∧
    honorRevocationPermitted .established .established = .established ∧
    honorRevocationPermitted .established .negated = .negated ∧
    honorRevocationPermitted .established .undetermined = .undetermined ∧
    payRegimeForRank .officer = .salarySystem ∧
    payRegimeForRank .nonCommissionedOfficer = .salarySystem ∧
    payRegimeForRank .conscript = .supplyLivingSystem ∧
    accompanyHukouEligible .officer .spouse .negated = .established ∧
    accompanyHukouEligible .nonCommissionedOfficer .spouse .established = .established ∧
    accompanyHukouEligible .nonCommissionedOfficer .spouse .negated = .negated ∧
    accompanyHukouEligible .nonCommissionedOfficer .spouse .undetermined = .undetermined ∧
    accompanyHukouEligible .conscript .spouse .established = .negated ∧
    art52SpousePlacement .stateOrganOrInstitution = .assignCorrespondingUnit ∧
    art52SpousePlacement .otherEmployerOrUnemployed = .guidanceTrainingAndPriorityAssist ∧
    art53HiringObligation .privateEnterprise (some true) = some .permissive ∧
    art53HiringObligation .privateEnterprise (some false) = some .notApplicable ∧
    art53HiringObligation .privateEnterprise none = none ∧
    art62PublicInterestSuitEligible .established .established .established = .established ∧
    art62PublicInterestSuitEligible .established .established .undetermined = .undetermined ∧
    art62PublicInterestSuitEligible .established .established .negated = .negated := by
  decide

example : coveredActivePersonnel (some .armedPolice) none .established = .undetermined := by decide
example : (deathPensionFor .martyr).martyrCertificate = true := by decide

-- 配偶已返岗，单位明确因其依法享受探亲假而解聘。返岗不改变休假事实。
example : spouseVisitDismissalProhibited .established .established = .established := by decide
example : spouseVisitDismissalProhibited .established .undetermined = .undetermined := by decide
example : spouseVisitDismissalProhibited .established .negated = .negated := by decide

-- 家属尚未起诉，侵害待核实，维权困难已认定。
example : (art60Art61RightsRemedy .militaryFamily .undetermined .negated .established).priorityLegalAidAndJudicialRelief =
    .established := by decide

end CnLaw.Semantics.ServicememberStatus
