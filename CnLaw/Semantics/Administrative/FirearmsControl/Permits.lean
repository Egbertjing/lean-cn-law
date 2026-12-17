import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国枪支管理法》第6至12条选段的权限、证件与地域限制

2015-04-24 第二次修正并施行，正文见
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_03a88157bf8a49c19f6b35a2e3ce5c19.html

先对照第6、8条的单位资格和权限，再核公务权限、配购证件、申请期限及携带禁令。
每次核同一事项。主体、对象或事实一致性未确认时不作个案结论。
否定只表示所问要件不成立，不推导许可效力、免责或处罚。
-/

namespace CnLaw.Semantics.FirearmsControl.Permits
open CnLaw CnLaw.Organization

/-- 仅在适用范围及事实一致性均获确认时采用要件判断。 -/
@[legal_auxiliary "各模型共用的三值结果保护，具体适用条件由调用方提供"]
private def scopedResult (scope result : FactStatus) : FactStatus :=
  if scope = .established then result else .undetermined

/-- 左右两项分别是竞技单位与营业性射击场。 -/
@[legal_model, legal_non_action] inductive SportUnit where
  | competitive
  | commercial
  deriving DecidableEq, Repr

@[legal_model] def sportUnits : LegalModel (List SportUnit) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 6 "1.1"
       "（一）经省级人民政府体育行政主管部门批准专门从事射击竞技体育运动的单位、经省级人民政府公安机关批准的营业性射击场，可以配置射击运动枪支；"
     methods := [.literal]
     conclusion := "两种单位各有其省级批准条件。"
     scopeNote := "只列本项单位类别，批准事实另核。" },
   [.competitive, .commercial]⟩

@[legal_model] def sportTerms : LegalModel.EnumerationMapping sportUnits where
  entries := [("专门从事射击竞技体育运动的单位", [.competitive]), ("营业性射击场", [.commercial])]

/-- 各字段均指同一射击运动枪支配置事项，分别核省级资格批准及中央审批程序。 -/
@[legal_model] structure SportRecord where
  provincialSportApproval : FactStatus
  provincialPoliceApproval : FactStatus
  nationalSportProposal : FactStatus
  provincialPoliceReport : FactStatus
  nationalPoliceApproval : FactStatus

@[legal_model] def qualification : LegalModel (SportUnit → SportRecord → FactStatus) :=
  ⟨{ source := sportUnits.reading.source
     methods := [.literal]
     conclusion := "省级体育主管部门批准与省级公安机关批准分别修饰不同单位。"
     scopeNote := "仅核第6条第1款第1项的批准条件，不代替第8条审批。" },
   fun u f => match u with
     | .competitive => f.provincialSportApproval
     | .commercial => f.provincialPoliceApproval⟩

theorem qualification_iff (u : SportUnit) (f : SportRecord) :
    qualification.expected u f = .established ↔
      (u = .competitive ∧ f.provincialSportApproval = .established) ∨
      (u = .commercial ∧ f.provincialPoliceApproval = .established) := by
  cases u <;> simp [qualification]

@[legal_model] def sportReview : LegalModel (Option SportUnit → SportRecord → FactStatus) :=
  ⟨{ source := sportUnits.reading.source.atPosition 8 "1"
       "专门从事射击竞技体育运动的单位配置射击运动枪支，由国务院体育行政主管部门提出，由国务院公安部门审批。营业性射击场配置射击运动枪支，由省级人民政府公安机关报国务院公安部门批准。"
     methods := [.literal, .systematic]
     supporting := [⟨qualification.reading.source, .relatedProvision, "分别核对单位资格。"⟩]
     conclusion := "两类均核国务院公安部门批准，前置提出或报请机关随单位而变。"
     scopeNote := "核对资格与审批记录，未判持枪证件。"
     externalFacts := ["单位分类和材料一致性不明或范围外用 none。提出、报请须对应所核审批程序。"] },
   fun unit f => match unit with
     | none => .undetermined
     | some u => (qualification.expected u f).and
         ((match u with
           | .competitive => f.nationalSportProposal
           | .commercial => f.provincialPoliceReport).and f.nationalPoliceApproval)⟩

@[legal_model] def sportIssue : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := sportUnits.reading.source.atPosition 8 "2"
       "配置射击运动枪支时，由省级人民政府公安机关发给民用枪支持枪证件。"
     methods := [.literal]
     conclusion := "配置时单核省级公安机关发给持枪证件，中央批准不能代替。"
     scopeNote := "两项输入为配置事实及该发证事实，前者含适用范围及记录一致性。" },
   scopedResult⟩

theorem competitive_iff (f : SportRecord) :
    sportReview.expected (some .competitive) f = .established ↔
      f.provincialSportApproval = .established ∧ f.nationalSportProposal = .established ∧
      f.nationalPoliceApproval = .established := by
  simp only [sportReview, qualification, FactStatus.and_eq_established_iff]

theorem commercial_iff (f : SportRecord) :
    sportReview.expected (some .commercial) f = .established ↔
      f.provincialPoliceApproval = .established ∧ f.provincialPoliceReport = .established ∧
      f.nationalPoliceApproval = .established := by
  simp only [sportReview, qualification, FactStatus.and_eq_established_iff]

theorem sport_limits (f : SportRecord) (s i : FactStatus) :
    sportReview.expected none f = .undetermined ∧
    (sportIssue.expected s i = .established ↔ s = .established ∧ i = .established) := by
  cases s <;> cases i <;> exact ⟨rfl, by decide⟩

/-! ## 第7条的公务用枪审批和发证 -/

/-- 第7条的两种公安机关类别，分别指国务院公安部门、省级人民政府公安机关。 -/
@[legal_model, legal_non_action] inductive PoliceLevel where
  | national
  | provincial
  deriving DecidableEq, Repr

@[legal_model] def officialReview : LegalModel ((PoliceLevel → FactStatus) → FactStatus) :=
  ⟨{ source := sportUnits.reading.source.atPosition 7 "1"
       "配备公务用枪，由国务院公安部门或者省级人民政府公安机关审批。"
     methods := [.literal]
     conclusion := "任一列明机关审批即满足本款机关范围。"
     scopeNote := "单核审批机关类别，具体管辖和第5条主体另核。" },
   fun r => (r .national).or (r .provincial)⟩

@[legal_model] def officialPair :
    LegalModel (FactStatus → (PoliceLevel → FactStatus) → (PoliceLevel → FactStatus) → FactStatus) :=
  ⟨{ source := sportUnits.reading.source.atPosition 7 "2"
       "配备公务用枪时，由国务院公安部门或者省级人民政府公安机关发给公务用枪持枪证件。"
     methods := [.literal, .systematic]
     supporting := [⟨officialReview.reading.source, .relatedProvision, "另核审批机关。"⟩]
     conclusion := "两个环节各列两类机关，逐项核范围，不另加同一机关条件。"
     scopeNote := "只核配备时两环节机关类别，不认定任意组合均有个案权限。"
     externalFacts := ["公务配备事项和记录一致性、审批及公务用枪持枪证件发给记录。"] },
   fun s a i => scopedResult s ((officialReview.expected a).and ((i .national).or (i .provincial)))⟩

@[legal_model] def approvalLevels : LegalModel (List PoliceLevel) :=
  ⟨{ source := officialReview.reading.source
     methods := [.literal]
     conclusion := "两类公安机关均在本款审批机关范围内。"
     scopeNote := "只列公务用枪审批机关类别。" },
   [.national, .provincial]⟩

@[legal_model] def approvalTerms : LegalModel.EnumerationMapping approvalLevels where
  entries := [("国务院公安部门", [.national]), ("省级人民政府公安机关", [.provincial])]

@[legal_model] def issuanceLevels : LegalModel (List PoliceLevel) :=
  ⟨{ source := officialPair.reading.source
     methods := [.literal]
     conclusion := "两类公安机关均在本款发证机关范围内。"
     scopeNote := "只列公务用枪发证机关类别。" },
   [.national, .provincial]⟩

@[legal_model] def issuanceTerms : LegalModel.EnumerationMapping issuanceLevels where
  entries := [("国务院公安部门", [.national]), ("省级人民政府公安机关", [.provincial])]

theorem official_pair_iff (s : FactStatus) (a i : (PoliceLevel → FactStatus)) :
    officialPair.expected s a i = .established ↔ s = .established ∧
      (a .national = .established ∨ a .provincial = .established) ∧
      (i .national = .established ∨ i .provincial = .established) := by
  have alt (x y : FactStatus) : x.or y = .established ↔
      x = .established ∨ y = .established := by cases x <;> cases y <;> decide
  cases s <;> simp [officialPair, scopedResult, officialReview, FactStatus.and_eq_established_iff, alt]

/-! ## 第9、10条的配购证件 -/

/-- 第9条的狩猎场事项。机关层级没有对应者或替代依据待查时，市级环节留待核实。 -/
@[legal_model] structure GroundRecord where
  coherentGroundCase : FactStatus
  forestryApprovalDocument : FactStatus
  policeReviewAtLeastProvincial : FactStatus
  cityPurchaseCertificate : FactStatus

@[legal_model] def groundReview : LegalModel (GroundRecord → FactStatus) :=
  ⟨{ source := sportUnits.reading.source.atPosition 9 "1"
       "狩猎场配置猎枪，凭省级以上人民政府林业行政主管部门的批准文件，报省级以上人民政府公安机关审批，由设区的市级人民政府公安机关核发民用枪支配购证件。"
     methods := [.literal]
     conclusion := "林业批准文件和公安审批均含省级本级，配购证件另核设区的市级公安机关。"
     scopeNote := "仅核狩猎场配置猎枪的三个环节，不推定替代管辖。"
     externalFacts := ["事项及记录一致性、林业文件签发层级与效力、公安审批层级及配购证件核发。"] },
   fun f => scopedResult f.coherentGroundCase (f.forestryApprovalDocument.and
     (f.policeReviewAtLeastProvincial.and f.cityPurchaseCertificate))⟩

theorem ground_iff (f : GroundRecord) :
    groundReview.expected f = .established ↔ f.coherentGroundCase = .established ∧
      f.forestryApprovalDocument = .established ∧ f.policeReviewAtLeastProvincial = .established ∧
      f.cityPurchaseCertificate = .established := by
  by_cases h : f.coherentGroundCase = .established <;>
    simp [groundReview, scopedResult, h, FactStatus.and_eq_established_iff]

/-- 受理机关是否已经审查批准，与是否已经报请分开。 -/
@[legal_model] def referralDue : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := sportUnits.reading.source.atPosition 10 "2"
       "受理申请的公安机关审查批准后，应当报请设区的市级人民政府公安机关核发民用枪支配购证件。"
     methods := [.literal]
     conclusion := "受理机关审查批准后触发报请义务，单有受理不足。"
     scopeNote := "第一项为本条申请已由公安机关受理且记录一致，第二项为该机关批准。第1款申请去向与材料不在此核验。" },
   scopedResult⟩

@[legal_model] def referralCheck :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := referralDue.reading.source
     methods := [.literal]
     conclusion := "仅核批准后是否向设区的市级公安机关报请核发配购证件。"
     scopeNote := "第三项指批准后向法定机关报请的事实，不要求已经核发。" },
   fun s a r => scopedResult (referralDue.expected s a) r⟩

theorem referral_iff (s a r : FactStatus) :
    (referralDue.expected s a = .established ↔ s = .established ∧ a = .established) ∧
    (referralCheck.expected s a r = .established ↔
      s = .established ∧ a = .established ∧ r = .established) := by
  cases s <;> cases a <;> cases r <;> decide

theorem city_unresolved (r : FactStatus) :
    groundReview.expected ⟨.established, .established, .established, .undetermined⟩ = .undetermined ∧
    referralDue.expected .established .established = .established ∧
    referralCheck.expected .established .established .undetermined = .undetermined ∧
    referralCheck.expected .established .undetermined r = .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 第11条的申请期限 -/

/-- 已提出申请。s 核实适用对象、先后顺序及记录一致性，d 为配购后依法计入日数，
i 表示向原配购证件核发机关申请。零表示配购之后尚无计入日。 -/
@[legal_model] def filing : LegalModel (FactStatus → Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := sportUnits.reading.source.atPosition 11 "1"
       "配购猎枪、麻醉注射枪的单位和个人，必须在配购枪支后三十日内向核发民用枪支配购证件的公安机关申请领取民用枪支持枪证件。"
     methods := [.literal]
     conclusion := "三十日内含第三十日，截止行为为申请，申请须向原核发机关提出。"
     scopeNote := "仅核上述单位和个人已提出的持枪证件申请，不计算发证期限。"
     externalFacts := ["配购与申请的顺序、依法计入的日数及机关同一性。日期无效或计日未核用 none。"] },
   fun s d i => scopedResult s (match d with
     | none => FactStatus.undetermined.and i
     | some n => (FactStatus.ofBool (decide (n ≤ 30))).and i)⟩

theorem filing_iff (s i : FactStatus) (n : Nat) :
    filing.expected s (some n) i = .established ↔
      s = .established ∧ n ≤ 30 ∧ i = .established := by
  by_cases h : n ≤ 30 <;> cases s <;> cases i <;> simp [filing, scopedResult, h, FactStatus.ofBool] <;> decide

theorem filing_edges (i : FactStatus) :
    filing.expected .established (some 0) i = i ∧
    filing.expected .established (some 29) i = i ∧
    filing.expected .established (some 30) i = i ∧
    filing.expected .established (some 31) i = .negated := by
  cases i <;> decide

theorem missing_days (s i : FactStatus) :
    filing.expected s none i =
      if s = .established ∧ i = .negated then .negated else .undetermined := by
  cases s <;> cases i <;> decide

theorem outside_scope (s : FactStatus) (h : s ≠ .established) (d : Option Nat) (i : FactStatus) :
    filing.expected s d i = .undetermined := by
  simp [filing, scopedResult, h]

/-! ## 第12条的两种地域限制 -/

/-- 营业性射击场与狩猎场。 -/
@[legal_model, legal_non_action] inductive Venue where
  | range
  | ground
  deriving DecidableEq, Repr

@[legal_model] def venueTypes : LegalModel (List Venue) :=
  ⟨{ source := sportUnits.reading.source.atPosition 12 "1"
       "营业性射击场、狩猎场配置的民用枪支不得携带出营业性射击场、狩猎场。"
     methods := [.literal]
     conclusion := "仅列本款配置主体。"
     scopeNote := "不扩及其他配置主体。" },
   [.range, .ground]⟩

@[legal_model] def venueTerms : LegalModel.EnumerationMapping venueTypes where
  entries := [("营业性射击场", [.range]), ("狩猎场", [.ground])]

@[legal_model] def venueBan :
    LegalModel (Option Venue → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := venueTypes.reading.source
     methods := [.literal]
     conclusion := "配置场所与携出界限对应，核民用枪支是否被携出原配置场所。"
     scopeNote := "只判所述携出禁令是否命中，不据此判断其他携带行为合法。"
     externalFacts := ["主体、配置对象未核实、范围外或记录冲突用 none。后两项分别为携出营业性射击场、狩猎场的事实。"] },
   fun subject left right => match subject with
     | some .range => left
     | some .ground => right
     | none => .undetermined⟩

theorem venue_ban_iff (u : Option Venue) (l r : FactStatus) :
    venueBan.expected u l r = .established ↔
      (u = some .range ∧ l = .established) ∨ (u = some .ground ∧ r = .established) := by
  cases u with
  | none => simp [venueBan]
  | some v => cases v <;> simp [venueBan]

/-- 猎民与牧民。 -/
@[legal_model, legal_non_action] inductive Holder where
  | hunter
  | herder
  deriving DecidableEq, Repr

@[legal_model] def regionTypes : LegalModel (List Holder) :=
  ⟨{ source := sportUnits.reading.source.atPosition 12 "2"
       "猎民、牧民配置的猎枪不得携带出猎区、牧区。"
     methods := [.literal]
     conclusion := "仅列本款配置主体。"
     scopeNote := "不扩及其他配置主体。" },
   [.hunter, .herder]⟩

@[legal_model] def regionTerms : LegalModel.EnumerationMapping regionTypes where
  entries := [("猎民", [.hunter]), ("牧民", [.herder])]

@[legal_model] def regionBan :
    LegalModel (Option Holder → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := regionTypes.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨sportUnits.reading.source.atPosition 6 "2"
       "猎民在猎区、牧民在牧区，可以申请配置猎枪。猎区和牧区的区域由省级人民政府划定。",
       .relatedProvision, "按第6条主体与区域的对应关系理解。"⟩]
     conclusion := "按猎民对应猎区、牧民对应牧区核猎枪携出事实。"
     scopeNote := "只判所述携出禁令是否命中，不据此判断其他携带行为合法。"
     externalFacts := ["主体、配置对象未核实、范围外或记录冲突用 none。后两项分别为携出猎区、牧区的事实。"] },
   fun subject left right => match subject with
     | some .hunter => left
     | some .herder => right
     | none => .undetermined⟩

theorem region_ban_iff (u : Option Holder) (l r : FactStatus) :
    regionBan.expected u l r = .established ↔
      (u = some .hunter ∧ l = .established) ∨ (u = some .herder ∧ r = .established) := by
  cases u with
  | none => simp [regionBan]
  | some v => cases v <;> simp [regionBan]

theorem unverified_subject (l r : FactStatus) :
    venueBan.expected none l r = .undetermined ∧
    regionBan.expected none l r = .undetermined := by exact ⟨rfl, rfl⟩

example : regionBan.expected (some .hunter) .established .negated = .established ∧
    regionBan.expected (some .herder) .established .negated = .negated := by decide

-- 同一机关名称和同类事项在相邻条款反复出现，回归检查主引及地域辅引的定位。
example :
    [sportUnits.reading.source, officialReview.reading.source, officialPair.reading.source,
     sportReview.reading.source, sportIssue.reading.source, groundReview.reading.source,
     referralDue.reading.source, filing.reading.source, venueTypes.reading.source,
     regionTypes.reading.source].map (fun x => (x.provision.article, x.provision.paragraph)) =
    [(6, "1.1"), (7, "1"), (7, "2"), (8, "1"), (8, "2"), (9, "1"), (10, "2"),
     (11, "1"), (12, "1"), (12, "2")] ∧
    regionBan.reading.supporting.map (fun x =>
      (x.source.provision.article, x.source.provision.paragraph)) = [(6, "2")] := by decide

end CnLaw.Semantics.FirearmsControl.Permits
