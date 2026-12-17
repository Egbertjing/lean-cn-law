import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国生物安全法》风险评估、报告与活动限制
2024-04-26 修正并施行。https://www.mee.gov.cn/ywgz/fgbz/fl/202612/t20261209_1189054.shtml
第15、29条区分日常评估、事件触发和报告。第44至46条分别检查主体、等级和程序。
第56、57、59条按同一事项区分人类遗传资源批准、备案、禁止及合作义务。
三值只回答各项所问，否定不表示全面许可。输入缺证或证据相抵的单项保持未定。
-/

namespace CnLaw.Semantics.Biosecurity.Regime
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取确证条件，供各并列事实的证明复用"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_model, legal_non_action] inductive Ground where
  | risk | priority | event | other
  deriving DecidableEq

@[legal_model] def assessmentGrounds : LegalModel (List Ground) :=
  ⟨{ source := ⟨⟨.registered "cn_07_018", "2024-04-26", 15, "2"⟩,
        "有下列情形之一的，有关部门应当及时开展生物安全风险调查评估，依法采取必要的风险防控措施："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_07_018", "2024-04-26", 15, "2.1"⟩,
        "（一）通过风险监测或者接到举报发现可能存在生物安全风险；"⟩, .relatedProvision, "监测或举报。"⟩,
       ⟨⟨⟨.registered "cn_07_018", "2024-04-26", 15, "2.2"⟩,
        "（二）为确定监督管理的重点领域、重点项目，制定、调整生物安全相关名录或者清单；"⟩, .relatedProvision, "监管重点或名录清单。"⟩,
       ⟨⟨⟨.registered "cn_07_018", "2024-04-26", 15, "2.3"⟩,
        "（三）发生重大新发突发传染病、动植物疫情等危害生物安全的事件；"⟩, .relatedProvision, "危害事件。"⟩,
       ⟨⟨⟨.registered "cn_07_018", "2024-04-26", 15, "2.4"⟩,
        "（四）需要调查评估的其他情形。"⟩, .relatedProvision, "其他需要。"⟩]
     conclusion := "四项任一成立，第四项保留开放范围。"
     scopeNote := "只查有关部门及时评估事由。" }, [.risk, .priority, .event, .other]⟩

@[legal_model] def assessmentGroundsTerms : LegalModel.EnumerationMapping assessmentGrounds :=
  { entries := [("通过风险监测或者接到举报发现可能存在生物安全风险", [.risk]), ("为确定监督管理的重点领域、重点项目，制定、调整生物安全相关名录或者清单", [.priority]), ("发生重大新发突发传染病、动植物疫情等危害生物安全的事件", [.event]), ("需要调查评估的其他情形", [.other])] }

/-- 两个输出分别核对国家协调机制定期组织评估的两项要求是否同时满足，
以及有关部门及时评估和依法采取必要措施的触发条件。 -/
@[legal_model] structure Assessment where
  basedOnMonitoring : FactStatus
  periodicallyOrganized : FactStatus
  possibleRiskFromMonitoring : FactStatus
  possibleRiskFromTip : FactStatus
  priorityOrList : FactStatus
  harmfulEvent : FactStatus
  otherNeed : FactStatus

@[legal_model] def assessment : LegalModel (Assessment → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_018", "2024-04-26", 15, "1"⟩,
        "国家建立生物安全风险调查评估制度。国家生物安全工作协调机制应当根据风险监测的数据、资料等信息，定期组织开展生物安全风险调查评估。"⟩
     methods := [.literal]
     supporting := [⟨assessmentGrounds.reading.source, .relatedProvision, "有关部门另有及时评估义务。"⟩]
     conclusion := "定期组织须依据监测信息。有关部门的及时评估由任一项触发，不以定期工作欠缺为前提。"
     scopeNote := "不指定定期间隔，不判断已采取的措施是否必要。"
     externalFacts := ["评估依据与周期、风险发现渠道及第二至四项的事实归类。"] },
   fun a => (a.basedOnMonitoring.and a.periodicallyOrganized,
     (assessmentGrounds.expected.map fun
       | .risk => a.possibleRiskFromMonitoring.or a.possibleRiskFromTip
       | .priority => a.priorityOrList
       | .event => a.harmfulEvent
       | .other => a.otherNeed).foldr FactStatus.or .negated)⟩

theorem assessment_iff (a : Assessment) :
    ((assessment.expected a).1 = .established ↔
      a.basedOnMonitoring = .established ∧ a.periodicallyOrganized = .established) ∧
    ((assessment.expected a).2 = .established ↔
      (a.possibleRiskFromMonitoring = .established ∨ a.possibleRiskFromTip = .established) ∨
      a.priorityOrList = .established ∨ a.harmfulEvent = .established ∨
      a.otherNeed = .established) := by
  simp [assessment, assessmentGrounds, FactStatus.and_eq_established_iff, either]

/-- common 表示发现传染病或动植物疫病，cluster 表示发现不明原因聚集性疾病。
special 包括医疗机构、专业机构及其工作人员。返回及时报告与保护性措施两项义务。 -/
@[legal_model] def discovery :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_018", "2024-04-26", 29, "2"⟩,
        "医疗机构、专业机构及其工作人员发现传染病、动植物疫病或者不明原因的聚集性疾病的，应当及时报告，并采取保护性措施。"⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_07_018", "2024-04-26", 29, "1"⟩,
        "任何单位和个人发现传染病、动植物疫病的，应当及时向医疗机构、有关专业机构或者部门报告。"⟩, .relatedProvision, "一般报告义务也适用于特殊主体。"⟩]
     conclusion := "一般发现触发及时报告。特殊主体还须采取保护性措施，且发现不明原因聚集性疾病也触发两项义务。"
     scopeNote := "仅查义务触发，不计算小时数或判断受报机关。"
     externalFacts := ["主体身份、两类发现事实。"] },
   fun common cluster special =>
     (common.or (special.and cluster), special.and (common.or cluster))⟩

theorem cluster_only (special : FactStatus) :
    discovery.expected .negated .established special = (special, special) := by
  cases special <;> rfl

example (cluster special : FactStatus) :
    discovery.expected .established cluster special = (.established, special) := by
  cases special <;> rfl

@[legal_model, legal_action] inductive ReportAct where
  | conceal | falsify | delay | omit
  deriving DecidableEq

@[legal_model] def directActs : LegalModel (List ReportAct) :=
  ⟨{ source := ⟨⟨.registered "cn_07_018", "2024-04-26", 29, "3"⟩,
        "任何单位和个人不得瞒报、谎报、缓报、漏报"⟩
     methods := [.literal]
     conclusion := "本人实施的四种行为并列。"
     scopeNote := "限依法应当报告的事项。" }, [.conceal, .falsify, .delay, .omit]⟩

@[legal_model] def directActsTerms : LegalModel.EnumerationMapping directActs :=
  { entries := [("瞒报", [.conceal]), ("谎报", [.falsify]), ("缓报", [.delay]), ("漏报", [.omit])] }

@[legal_model] def directedActs : LegalModel (List ReportAct) :=
  ⟨{ source := ⟨⟨.registered "cn_07_018", "2024-04-26", 29, "3"⟩,
        "不得授意他人瞒报、谎报、缓报"⟩
     methods := [.literal]
     conclusion := "只取授意分句明列的三种行为。"
     scopeNote := "漏报不在本分句，另核阻碍。" }, [.conceal, .falsify, .delay]⟩

@[legal_model] def directedActsTerms : LegalModel.EnumerationMapping directedActs :=
  { entries := [("瞒报", [.conceal]), ("谎报", [.falsify]), ("缓报", [.delay])] }

@[legal_model] def reportingConcepts : LegalModel (ReportAct → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := directActs.reading.source
     methods := [.literal]
     supporting := [⟨directedActs.reading.source, .relatedProvision, "授意的对象取相同动作中的三种。"⟩]
     conclusion := "共享动作只表实施行为，具体报告方式由本条区分。"
     scopeNote := "不由上位动作推断责任。" }, fun _ => [.conduct]⟩

/-- 同一应报告事项，分别记录本人实施、授意他人与阻碍他人。 -/
@[legal_model] structure Interference where
  direct : ReportAct → FactStatus
  directed : ReportAct → FactStatus
  obstructed : FactStatus

@[legal_model] def reportingBan : LegalModel (FactStatus → Interference → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_018", "2024-04-26", 29, "3"⟩,
        "依法应当报告的，任何单位和个人不得瞒报、谎报、缓报、漏报，不得授意他人瞒报、谎报、缓报，不得阻碍他人报告。"⟩
     methods := [.literal]
     conclusion := "依法应报告是共同前提。本人漏报明列，授意项只列前三种，另查阻碍。"
     scopeNote := "任何单位和个人。应报告可另有法源，未明列的授意不当然合法。"
     externalFacts := ["法定报告义务、各行为，缓报须结合适用时限核定。"] },
   fun due i => due.and
     ((directActs.expected.map i.direct).foldr FactStatus.or
       ((directedActs.expected.map i.directed).foldr FactStatus.or i.obstructed))⟩

theorem reporting_ban_iff (due : FactStatus) (i : Interference) :
    reportingBan.expected due i = .established ↔ due = .established ∧
      (i.direct .conceal = .established ∨ i.direct .falsify = .established ∨
       i.direct .delay = .established ∨ i.direct .omit = .established ∨
       i.directed .conceal = .established ∨ i.directed .falsify = .established ∨
       i.directed .delay = .established ∨ i.obstructed = .established) := by
  simp only [reportingBan, directActs, directedActs, List.map, List.foldr,
    FactStatus.and_eq_established_iff, either]

example : reportingBan.expected .established
    ⟨fun _ => .negated, fun a => if a = .omit then .established else .negated, .undetermined⟩ =
      .undetermined := by decide

/-- 设立程序与个人禁令分列。手续指该事项依法适用的批准或备案已办妥。 -/
@[legal_model] def personalBan :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_018", "2024-04-26", 44, "2"⟩,
        "个人不得设立病原微生物实验室或者从事病原微生物实验活动。"⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_07_018", "2024-04-26", 44, "1"⟩,
        "设立病原微生物实验室，应当依法取得批准或者进行备案。"⟩, .relatedProvision, "设立手续单独核对。"⟩]
     conclusion := "个人设立或从事实验任一行为即落入禁令。另查设立是否欠缺法定手续。"
     scopeNote := "个人身份由外部认定，不从工作人员身份直接推定个人活动。"
     externalFacts := ["个人身份、设立、实验活动、适用手续是否完成。"] },
   fun person setup activity formalities =>
     (person.and (setup.or activity), setup.and formalities.not)⟩

theorem personal_setup (activity papers : FactStatus) :
    personalBan.expected .established .established activity papers =
      (.established, papers.not) := by cases papers <;> rfl

example (setup papers : FactStatus) :
    (personalBan.expected .established setup .established papers).1 = .established := by
  cases setup <;> rfl

/-- high 为高等级，否定为低等级，证据冲突为未决。只检查目录明确要求高等级的禁令。 -/
@[legal_model] def gradeBan : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_018", "2024-04-26", 45, "2"⟩,
        "从事病原微生物实验活动应当在相应等级的实验室进行。低等级病原微生物实验室不得从事国家病原微生物目录规定应当在高等级病原微生物实验室进行的病原微生物实验活动。"⟩
     methods := [.literal]
     conclusion := "低等级与目录要求高等级同时成立才命中本句禁令。"
     scopeNote := "对象为所查实验活动。一般相应等级要求仍须另核。"
     externalFacts := ["高低等级归类和目录要求。"] },
   fun high listed => high.not.and listed⟩

theorem grade_iff (h l : FactStatus) :
    gradeBan.expected h l = .established ↔ h = .negated ∧ l = .established := by
  cases h <;> cases l <;> decide

/-- 限已核定的实验室活动。分别输出双重义务触发、取得法定批准且已向批准部门报告。
第二项仅对已触发的场合评价。否认批准却肯定向批准部门报告的冲突输入保持未定。 -/
@[legal_model] def oversight :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_018", "2024-04-26", 46, "1"⟩,
        "高等级病原微生物实验室从事高致病性或者疑似高致病性病原微生物实验活动，应当经省级以上人民政府卫生健康或者农业农村主管部门批准，并将实验活动情况向批准部门报告。"⟩
     methods := [.literal]
     conclusion := "高等级实验室涉及高致病性或疑似情形均须批准并向批准部门报告。两项手续分别核对。"
     scopeNote := "省级以上含省级，卫生健康或农业农村主管部门须有相应权限。第二款另查。"
     externalFacts := ["等级、确证或疑似事实、有权部门批准及向该批准部门报告。"] },
   fun high confirmed suspected approval report =>
     let duty := high.and (confirmed.or suspected)
     (duty, if duty = .established then
       match approval, report with
       | .negated, .established => .undetermined
       | _, _ => approval.and report
      else .undetermined)⟩

theorem oversight_iff (h c s a r : FactStatus) :
    (oversight.expected h c s a r).2 = .established ↔
      (h = .established ∧ (c = .established ∨ s = .established)) ∧
      a = .established ∧ r = .established := by
  simp [oversight, FactStatus.and_eq_established_iff, either]
  split
  · rename_i hd
    simp only [hd, true_and]
    cases a <;> cases r <;> decide
  · simp_all

example : oversight.expected .established .established .negated .negated .established =
    (.established, .undetermined) := by decide

theorem suspected_requires_report (c : FactStatus) :
    oversight.expected .established c .established .established .negated =
      (.established, .negated) := by cases c <;> rfl

theorem unknown_grade (c s a r : FactStatus) :
    gradeBan.expected .undetermined .established = .undetermined ∧
    (oversight.expected .undetermined c s a r).2 = .undetermined := by
  cases c <;> cases s <;> exact ⟨rfl, rfl⟩

/-! ## 我国人类遗传资源。按每一项行为分别核定，不把试验备案扩至整个项目。 -/

@[legal_model, legal_non_action] inductive FilingField where
  | kinds | quantity | use
  deriving DecidableEq

@[legal_model] def filingFields : LegalModel (List FilingField) :=
  ⟨{ source := ⟨⟨.registered "cn_07_018", "2024-04-26", 56, "3"⟩,
        "拟使用的人类遗传资源种类、数量及用途"⟩
     methods := [.literal]
     conclusion := "三项内容须齐备。"
     scopeNote := "只列本款备案内容。" }, [.kinds, .quantity, .use]⟩

@[legal_model] def filingFieldsTerms : LegalModel.EnumerationMapping filingFields :=
  { entries := [("种类", [.kinds]), ("数量", [.quantity]), ("用途", [.use])] }

/-- 限已确认利用我国人类遗传资源开展国际科学研究合作的事项。
出境按本法原文核定。备案内容与时间分别查证。 -/
@[legal_model] structure Trial where
  domesticMarketingPurpose : FactStatus
  atTrialInstitution : FactStatus
  internationalClinicalTrial : FactStatus
  outbound : FactStatus
  filedBeforeStart : FactStatus
  kinds : FactStatus
  quantity : FactStatus
  use : FactStatus

/-- 两项输出为第三款免批且须备案的条件、事前向国务院卫生健康主管部门
所作备案是否具备本款明列的时间和内容。后者不反向决定前者。 -/
@[legal_model] def trial : LegalModel (Trial → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_018", "2024-04-26", 56, "3"⟩,
        "为了取得相关药品和医疗器械在我国上市许可，在临床试验机构利用我国人类遗传资源开展国际合作临床试验、不涉及人类遗传资源出境的，不需要批准；但是，在开展临床试验前应当将拟使用的人类遗传资源种类、数量及用途向国务院卫生健康主管部门备案。"⟩
     methods := [.literal]
     conclusion := "境内上市许可目的、机构、国际合作临床试验和不涉及出境须同时成立。备案须在开展前且具备三项内容。"
     scopeNote := "只查本款，第二项为独立形式条件，不能据以认定实际备案有效。"
     externalFacts := ["相关药品或医疗器械在我国上市许可目的、机构资格、试验性质、出境、向指定部门备案的时间与各项内容。"] },
   fun t => (t.domesticMarketingPurpose.and (t.atTrialInstitution.and
     (t.internationalClinicalTrial.and t.outbound.not)),
     t.filedBeforeStart.and (FactStatus.all (filingFields.expected.map fun
       | .kinds => t.kinds
       | .quantity => t.quantity
       | .use => t.use)))⟩

@[legal_auxiliary "三值否定确证条件"]
private theorem negative (a : FactStatus) :
    a.not = .established ↔ a = .negated := by cases a <;> decide

theorem trial_iff (t : Trial) :
    ((trial.expected t).1 = .established ↔
      t.domesticMarketingPurpose = .established ∧ t.atTrialInstitution = .established ∧
      t.internationalClinicalTrial = .established ∧ t.outbound = .negated) ∧
    ((trial.expected t).2 = .established ↔
      t.filedBeforeStart = .established ∧ t.kinds = .established ∧
      t.quantity = .established ∧ t.use = .established) := by
  simp only [trial, filingFields, List.map, FactStatus.all, FactStatus.and_established,
    FactStatus.and_eq_established_iff, negative, iff_self, and_self]

theorem late_filing (k q u : FactStatus) :
    trial.expected ⟨.established, .established, .established, .negated, .negated, k, q, u⟩ =
      (.established, .negated) := by rfl

@[legal_model, legal_action] inductive ExitMode where
  | transport | mail | carry
  deriving DecidableEq

@[legal_model] def modes : LegalModel (List ExitMode) :=
  ⟨{ source := ⟨⟨.registered "cn_07_018", "2024-04-26", 56, "1.4"⟩,
        "（四）将我国人类遗传资源材料运送、邮寄、携带出境。"⟩
     methods := [.literal]
     conclusion := "出境方式任一即足。"
     scopeNote := "仅限我国人类遗传资源材料。" }, [.transport, .mail, .carry]⟩

@[legal_model] def modesTerms : LegalModel.EnumerationMapping modes :=
  { entries := [("运送", [.transport]), ("邮寄", [.mail]), ("携带", [.carry])] }

@[legal_model] def modeConcepts : LegalModel (ExitMode → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := modes.reading.source
     methods := [.literal]
     conclusion := "三类均为实施材料出境行为，保留方式差别。"
     scopeNote := "不含单纯信息开放。" }, fun _ => [.conduct]⟩

@[legal_model, legal_non_action] inductive CollectionGround where
  | family | regional | prescribed
  deriving DecidableEq

@[legal_model] def grounds : LegalModel (List CollectionGround) :=
  ⟨{ source := ⟨⟨.registered "cn_07_018", "2024-04-26", 56, "1.1"⟩,
        "（一）采集我国重要遗传家系、特定地区人类遗传资源或者采集国务院卫生健康主管部门规定的种类、数量的人类遗传资源；"⟩
     methods := [.literal]
     conclusion := "前两类分别核定，第三类依主管部门规定整体核定。"
     scopeNote := "仅查采集范围。" }, [.family, .regional, .prescribed]⟩

@[legal_model] def groundsTerms : LegalModel.EnumerationMapping grounds :=
  { entries := [("重要遗传家系", [.family]), ("特定地区", [.regional]), ("规定的种类、数量", [.prescribed])] }

@[legal_model, legal_non_action] inductive Purpose where
  | care | blood | lawEnforcement | doping | funeral
  deriving DecidableEq

@[legal_model] def purposes : LegalModel (List Purpose) :=
  ⟨{ source := ⟨⟨.registered "cn_07_018", "2024-04-26", 56, "2"⟩,
        "以临床诊疗、采供血服务、查处违法犯罪、兴奋剂检测和殡葬等为目的"⟩
     methods := [.literal]
     conclusion := "列举目的以外仍须核定等字所及。"
     scopeNote := "只有相关活动才适用排除。" }, [.care, .blood, .lawEnforcement, .doping, .funeral]⟩

@[legal_model] def purposesTerms : LegalModel.EnumerationMapping purposes :=
  { entries := [("临床诊疗", [.care]), ("采供血服务", [.blood]), ("查处违法犯罪", [.lawEnforcement]), ("兴奋剂检测", [.doping]), ("殡葬", [.funeral])] }

/-- 每项已包含采集、保藏或相关活动的关联性。其他目的须有适用依据。 -/
@[legal_model] def excluded : LegalModel ((Purpose → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_018", "2024-04-26", 56, "2"⟩,
        "前款规定不包括以临床诊疗、采供血服务、查处违法犯罪、兴奋剂检测和殡葬等为目的采集、保藏人类遗传资源及开展的相关活动。"⟩
     methods := [.literal]
     conclusion := "明列目的或经核定的其他同类目的均可排除第一款，未知不自动排除。"
     scopeNote := "不延伸到独立的国际合作试验免批条件或主体禁令。"
     externalFacts := ["各目的及其与活动的关联，其他目的是否属于等字范围。"] },
   fun named other => (purposes.expected.map named).foldr FactStatus.or other⟩

theorem other_purpose (other : FactStatus) :
    excluded.expected (fun _ => .negated) other = other := by cases other <;> rfl

/-- 每次查同一行为。collection 各项均已包含采集行为，preserved 是保藏，
materialExit 限材料运送、邮寄或携带出境。目的排除须连同活动关联性核定。 -/
@[legal_model] structure ResourceAct where
  collection : CollectionGround → FactStatus
  preserved : FactStatus
  materialExit : ExitMode → FactStatus
  excludedPurposeAndActivity : FactStatus

/-- 第一、二、四项与第三项分开，第二款仅排除第一款，不能单凭目的推定第四款禁令消失。 -/
@[legal_model] def approval : LegalModel (ResourceAct → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_018", "2024-04-26", 56, "1"⟩,
        "从事下列活动，应当经国务院卫生健康主管部门批准："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_07_018", "2024-04-26", 56, "1.1"⟩,
        "（一）采集我国重要遗传家系、特定地区人类遗传资源或者采集国务院卫生健康主管部门规定的种类、数量的人类遗传资源；"⟩, .relatedProvision, "三类采集之一。"⟩,
       ⟨⟨⟨.registered "cn_07_018", "2024-04-26", 56, "1.2"⟩,
        "（二）保藏我国人类遗传资源；"⟩, .relatedProvision, "独立保藏事由。"⟩,
       ⟨⟨⟨.registered "cn_07_018", "2024-04-26", 56, "1.4"⟩,
        "（四）将我国人类遗传资源材料运送、邮寄、携带出境。"⟩, .relatedProvision, "材料出境事由。"⟩,
       ⟨⟨⟨.registered "cn_07_018", "2024-04-26", 56, "2"⟩,
        "前款规定不包括以临床诊疗、采供血服务、查处违法犯罪、兴奋剂检测和殡葬等为目的采集、保藏人类遗传资源及开展的相关活动。"⟩, .relatedProvision, "目的及相关活动一并核定，保留等字范围。"⟩]
     conclusion := "采集任一列明类别、保藏或材料出境，且不属第二款排除时，触发国务院卫生健康主管部门批准要求。"
     scopeNote := "仅查第一、二、四项批准事由，不表示主体有资格取得批准。"
     externalFacts := ["重要遗传家系、特定地区、主管部门规定的种类数量、保藏、材料出境和第二款适用。"] },
   fun a => a.excludedPurposeAndActivity.not.and
     (((grounds.expected.map a.collection).foldr FactStatus.or .negated).or
       (a.preserved.or ((modes.expected.map a.materialExit).foldr FactStatus.or .negated)))⟩

theorem approval_iff (a : ResourceAct) :
    approval.expected a = .established ↔ a.excludedPurposeAndActivity = .negated ∧
      ((a.collection .family = .established ∨ a.collection .regional = .established ∨
        a.collection .prescribed = .established) ∨
        a.preserved = .established ∨ a.materialExit .transport = .established ∨
        a.materialExit .mail = .established ∨ a.materialExit .carry = .established) := by
  simp [approval, grounds, modes, FactStatus.and_eq_established_iff, negative, either]

theorem excluded_activity (a : ResourceAct) :
    approval.expected { a with excludedPurposeAndActivity := .established } = .negated := by rfl

/-- 对已确定的第三项合作，输入第二款排除事实及试验事实。 -/
@[legal_model] def cooperation : LegalModel (FactStatus → Trial → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_018", "2024-04-26", 56, "1.3"⟩,
        "（三）利用我国人类遗传资源开展国际科学研究合作；"⟩
     methods := [.literal]
     supporting := [
       ⟨approval.reading.source, .relatedProvision, "第一款统领批准义务。"⟩,
       ⟨⟨⟨.registered "cn_07_018", "2024-04-26", 56, "2"⟩,
        "前款规定不包括以临床诊疗、采供血服务、查处违法犯罪、兴奋剂检测和殡葬等为目的采集、保藏人类遗传资源及开展的相关活动。"⟩, .relatedProvision, "排除符合第二款的活动。"⟩,
       ⟨trial.reading.source, .relatedProvision, "另核临床试验例外。"⟩]
     conclusion := "第二款排除或第三款免批任一成立，第三项均不产生本项批准要求。"
     scopeNote := "单独判断第三项，独立采集、保藏和出境事项另查。"
     externalFacts := ["第二款适用与国际合作临床试验各项事实。"] },
   fun excluded t => excluded.not.and (trial.expected t).1.not⟩

theorem cooperation_iff (e : FactStatus) (t : Trial) :
    cooperation.expected e t = .established ↔
      e = .negated ∧ (trial.expected t).1 = .negated := by
  simp only [cooperation, FactStatus.and_eq_established_iff, negative]

theorem outbound_boundary (f k q u : FactStatus) :
    let check := fun x => cooperation.expected .negated
      ⟨.established, .established, .established, x, f, k, q, u⟩
    check .negated = .negated ∧ check .undetermined = .undetermined ∧
    check .established = .established := by exact ⟨rfl, rfl, rfl⟩

@[legal_model, legal_non_action] inductive PartyGround where
  | org | individual | founded | controlled
  deriving DecidableEq

@[legal_model] def actors : LegalModel (List PartyGround) :=
  ⟨{ source := ⟨⟨.registered "cn_07_018", "2024-04-26", 56, "4"⟩,
        "境外组织、个人及其设立或者实际控制的机构"⟩
     methods := [.literal]
     conclusion := "境外限定组织和个人，设立或实际控制任一可及机构。"
     scopeNote := "限行为人。" }, [.org, .individual, .founded, .controlled]⟩

@[legal_model] def actorsTerms : LegalModel.EnumerationMapping actors :=
  { entries := [("境外组织", [.org]), ("个人", [.individual]), ("设立", [.founded]), ("实际控制", [.controlled])] }

@[legal_model] def recipients : LegalModel (List PartyGround) :=
  ⟨{ source := ⟨⟨.registered "cn_07_018", "2024-04-26", 57, "1"⟩,
        "境外组织、个人及其设立或者实际控制的机构"⟩
     methods := [.literal]
     conclusion := "境外限定组织和个人，设立或实际控制任一可及机构。"
     scopeNote := "限信息接收方。" }, [.org, .individual, .founded, .controlled]⟩

@[legal_model] def recipientsTerms : LegalModel.EnumerationMapping recipients :=
  { entries := [("境外组织", [.org]), ("个人", [.individual]), ("设立", [.founded]), ("实际控制", [.controlled])] }

/-- 境外组织或个人、由其设立的机构、由其实际控制的机构分别取证。
同一组身份标准可用于行为人或信息接收方，二者须分别核定。 -/
@[legal_model] structure OverseasParty where
  overseasOrganization : FactStatus
  overseasIndividual : FactStatus
  institutionEstablishedByThem : FactStatus
  institutionControlledByThem : FactStatus

@[legal_model] def overseas (basis : List PartyGround) (p : OverseasParty) : FactStatus :=
  (basis.map fun
    | .org => p.overseasOrganization
    | .individual => p.overseasIndividual
    | .founded => p.institutionEstablishedByThem
    | .controlled => p.institutionControlledByThem).foldr FactStatus.or .negated

@[legal_model] def foreignBan :
    LegalModel (OverseasParty → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_018", "2024-04-26", 56, "4"⟩,
        "境外组织、个人及其设立或者实际控制的机构不得在我国境内采集、保藏我国人类遗传资源，不得向境外提供我国人类遗传资源。"⟩
     methods := [.literal]
     conclusion := "境内限制分别修饰采集、保藏。向境外提供另列，不加境内行为地条件。"
     scopeNote := "只查禁止范围，主体未命中也不授予活动许可。"
     externalFacts := ["行为人身份、境内采集、境内保藏、向境外提供我国人类遗传资源。"] },
   fun p collect store supply => (overseas actors.expected p).and ((collect.or store).or supply)⟩

theorem foreign_ban_iff (p : OverseasParty) (c b s : FactStatus) :
    foreignBan.expected p c b s = .established ↔
      (p.overseasOrganization = .established ∨ p.overseasIndividual = .established ∨
       p.institutionEstablishedByThem = .established ∨
       p.institutionControlledByThem = .established) ∧
      ((c = .established ∨ b = .established) ∨ s = .established) := by
  simp [foreignBan, actors, overseas, FactStatus.and_eq_established_iff, either]

/-- 信息接收方与提供方分离。输出义务触发及事先报告、提交备份两项是否齐备。 -/
@[legal_model] def information :
    LegalModel (OverseasParty → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_018", "2024-04-26", 57, "1"⟩,
        "将我国人类遗传资源信息向境外组织、个人及其设立或者实际控制的机构提供或者开放使用的，应当向国务院卫生健康主管部门事先报告并提交信息备份。"⟩
     methods := [.literal]
     conclusion := "向规定对象提供信息或开放使用均触发义务。向国务院卫生健康主管部门事先报告与提交备份分别核验。"
     scopeNote := "第二项只核手续组合，不判断可否提供，也不从信息开放推定材料出境。"
     externalFacts := ["接收方身份、提供或开放我国人类遗传资源信息、事先报告与提交备份。"] },
   fun p supply access prior backup =>
     ((overseas recipients.expected p).and (supply.or access), prior.and backup)⟩

theorem access_only (p : OverseasParty) (r b : FactStatus) :
    information.expected p .negated .established r b = (overseas recipients.expected p, r.and b) := by
  change ((overseas recipients.expected p).and .established, r.and b) = _
  cases overseas recipients.expected p <;> rfl

theorem backup_needed (x y z s : FactStatus) :
    information.expected ⟨x, y, z, .established⟩ s .established .established .negated =
      (.established, .negated) := by cases x <;> cases y <;> cases z <;> cases s <;> rfl

/-- 限我国人类遗传资源国际科研合作。分别检查中方单位和研究人员的参与及权益。 -/
@[legal_model] structure Participation where
  unitThroughout : FactStatus
  unitSubstantive : FactStatus
  researchersThroughout : FactStatus
  researchersSubstantive : FactStatus
  lawfulSharing : FactStatus

@[legal_model] def participation : LegalModel (Participation → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_018", "2024-04-26", 59, "2"⟩,
        "利用我国人类遗传资源和生物资源开展国际科学研究合作，应当保证中方单位及其研究人员全过程、实质性地参与研究，依法分享相关权益。"⟩
     methods := [.literal]
     conclusion := "单位和研究人员均须全过程且实质参与，另须依法分享相关权益。"
     scopeNote := "取人类遗传资源合作情形，不推定具体权益比例。"
     externalFacts := ["双方参与的阶段与实质、依法分享权益情况。"] },
   fun p => (p.unitThroughout.and p.unitSubstantive).and
     ((p.researchersThroughout.and p.researchersSubstantive).and p.lawfulSharing)⟩

theorem participation_iff (p : Participation) :
    participation.expected p = .established ↔
      (p.unitThroughout = .established ∧ p.unitSubstantive = .established) ∧
      (p.researchersThroughout = .established ∧ p.researchersSubstantive = .established) ∧
      p.lawfulSharing = .established := by
  simp only [participation, FactStatus.and_eq_established_iff]

theorem filing_does_not_supply_participation (p : Participation) :
    let t : Trial := ⟨.established, .established, .established, .negated,
      .established, .established, .established, .established⟩
    cooperation.expected .negated t = .negated ∧ (trial.expected t).2 = .established ∧
    participation.expected { p with researchersSubstantive := .negated } = .negated := by
  cases p with
  | mk a b c d e => cases a <;> cases b <;> cases c <;> exact ⟨rfl, rfl, rfl⟩

-- 按法条核对主引和辅引。单改条号不会改变计算值，须另查引文是否挂错款项。
example :
    [assessment.reading, assessmentGrounds.reading].flatMap
      (fun r => (r.source :: r.supporting.map (·.source)).map
        (fun src => (src.provision.article, src.provision.paragraph))) =
      [(15, "1"), (15, "2"), (15, "2"), (15, "2.1"), (15, "2.2"), (15, "2.3"), (15, "2.4")] := by decide

example :
    [discovery.reading, directActs.reading, directedActs.reading, reportingBan.reading].flatMap
      (fun r => (r.source :: r.supporting.map (·.source)).map
        (fun src => (src.provision.article, src.provision.paragraph))) =
      [(29, "2"), (29, "1"), (29, "3"), (29, "3"), (29, "3")] := by decide

example :
    [personalBan.reading].flatMap
      (fun r => (r.source :: r.supporting.map (·.source)).map
        (fun src => (src.provision.article, src.provision.paragraph))) =
      [(44, "2"), (44, "1")] := by decide

example :
    [gradeBan.reading].flatMap
      (fun r => (r.source :: r.supporting.map (·.source)).map
        (fun src => (src.provision.article, src.provision.paragraph))) =
      [(45, "2")] := by decide

example :
    [oversight.reading].flatMap
      (fun r => (r.source :: r.supporting.map (·.source)).map
        (fun src => (src.provision.article, src.provision.paragraph))) =
      [(46, "1")] := by decide

example :
    [approval.reading, cooperation.reading].flatMap
      (fun r => (r.source :: r.supporting.map (·.source)).map
        (fun src => (src.provision.article, src.provision.paragraph))) =
      [(56, "1"), (56, "1.1"), (56, "1.2"), (56, "1.4"), (56, "2"), (56, "1.3"), (56, "1"), (56, "2"), (56, "3")] := by decide

example :
    [grounds.reading, modes.reading, purposes.reading, excluded.reading, filingFields.reading, trial.reading, actors.reading, foreignBan.reading].flatMap
      (fun r => (r.source :: r.supporting.map (·.source)).map
        (fun src => (src.provision.article, src.provision.paragraph))) =
      [(56, "1.1"), (56, "1.4"), (56, "2"), (56, "2"), (56, "3"), (56, "3"), (56, "4"), (56, "4")] := by decide

example :
    [recipients.reading, information.reading].flatMap
      (fun r => (r.source :: r.supporting.map (·.source)).map
        (fun src => (src.provision.article, src.provision.paragraph))) =
      [(57, "1"), (57, "1")] := by decide

example :
    [participation.reading].flatMap
      (fun r => (r.source :: r.supporting.map (·.source)).map
        (fun src => (src.provision.article, src.provision.paragraph))) =
      [(59, "2")] := by decide

end CnLaw.Semantics.Biosecurity.Regime
