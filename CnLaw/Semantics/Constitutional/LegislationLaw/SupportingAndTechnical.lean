import CnLaw.Semantics.Constitutional.Legislation.Editions
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国立法法》公布、体例、配套期限与立法支持制度（第60至71条）

对应 2023 年第二次修正文本（2023-03-13 修正，2023-03-15 施行，语料 `corpus/legislation_law.md`）。
本模块建模第二章第五节后半部全部十二条：未获通过法律案的重新提出与大会专属审议（第60条）、
施行日期明示要求（第61条）、主席令载明事项与三类刊载载体及公报标准文本（第62条）、法律修改废止
与新文本公布及废止主席令例外（第63条）、与其他法律不一致的说明与同步修废议案（第64条）、
编章节条款项目体例与题注规范（第65条）、专门事项配套规定一年公历期限与逾期说明义务（第66条，
公历年采用 `CnLaw.Kernel.TimePeriod`）、立法后评估（第67条）、有关法律问题决定的适用（第68条）、
法律询问答复备案（第69条）、基层立法联系点（第70条）及立法宣传（第71条）。
-/
namespace CnLaw.Semantics.Constitutional.LegislationLaw.SupportingAndTechnical

open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Constitutional.Legislation.Editions
open CnLaw.Semantics.OrganizationAuthority

/-! ## 第60条：表决未通过法律案的重新提出与全国人大专属规则 -/

@[legal_model] structure ResubmittedBillFacts where
  rejectedByNpcPlenary : Bool
  sponsorConsidersNecessary : FactStatus
  followedStatutoryProcedure : FactStatus
  listedByPresidiumOrCouncil : FactStatus
  submittedToNpcPlenary : FactStatus
  deriving DecidableEq, Repr

/-- 第60条：未获全国人大通过的法律案重新提出时，必须提请全国人大审议决定（不得转由常委会替代通过）。 -/
@[legal_model] def art60ResubmissionValid : LegalModel (ResubmittedBillFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 60) "1"
       "交付全国人民代表大会及其常务委员会全体会议表决未获得通过的法律案，如果提案人认为必须制定该法律，可以按照法律规定的程序重新提出，由主席团、委员长会议决定是否列入会议议程；其中，未获得全国人民代表大会通过的法律案，应当提请全国人民代表大会审议决定。"
     methods := [.literal]
     conclusion := "表决未通过法律案可按法定程序重新提出并由主席团或委员长会议决定是否列入议程；曾未获全国人大通过的，必须提请全国人大审议决定。"
     scopeNote := "防止将大会否决的法律案转交常委会绕过全国人大。"
     externalFacts := ["原否决机关、提案人必要性判断、程序合规、列入议程决定及提请机关。"] },
   fun f =>
     let npcGate := if f.rejectedByNpcPlenary then f.submittedToNpcPlenary else .established
     FactStatus.all [f.sponsorConsidersNecessary, f.followedStatutoryProcedure,
       f.listedByPresidiumOrCouncil, npcGate]⟩

theorem art60_npc_rejected_bill_must_return_to_npc (n p l : FactStatus) :
    art60ResubmissionValid.expected ⟨true, n, p, l, .negated⟩ = .negated ∧
    art60ResubmissionValid.expected ⟨false, .established, .established, .established, .negated⟩ = .established := by
  cases n <;> cases p <;> cases l <;> decide

/-! ## 第61条：法律应当明确规定施行日期 -/

@[legal_model] def art61ExplicitEffectiveDate : LegalModel (Option Ymd → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 61) "1"
       "法律应当明确规定施行日期。"
     methods := [.literal]
     conclusion := "法律文本须明示一个合法的公历施行日期；缺失日期或载明非法日期不符合本条要求。"
     scopeNote := "仅校验施行日期是否存在且公历有效，不处理条文保留原制定施行日的历史衔接（见第120条）。"
     externalFacts := ["法律文本中载明的施行日期。"] },
   fun d? => match d? with
     | none => .negated
     | some d => FactStatus.ofBool d.valid⟩

theorem art61_missing_or_invalid_date_rejected :
    art61ExplicitEffectiveDate.expected none = .negated ∧
    art61ExplicitEffectiveDate.expected (some ⟨2023, 2, 29⟩) = .negated ∧
    art61ExplicitEffectiveDate.expected (some ⟨2023, 3, 15⟩) = .established := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 第62条：主席令载明事项、三大刊载载体与常委会公报标准文本 -/

@[legal_model, legal_non_action] inductive LawPublicationMedium where
  | npcscGazette
  | npcWebsite
  | nationalNewspaper
  deriving DecidableEq, Repr

@[legal_model] def lawPublicationMedia : LegalModel (List LawPublicationMedium) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 62) "2"
       "法律签署公布后，法律文本以及法律草案的说明、审议结果报告等，应当及时在全国人民代表大会常务委员会公报和中国人大网以及在全国范围内发行的报纸上刊载。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 62) "3"
       "在常务委员会公报上刊登的法律文本为标准文本。",
       .relatedProvision, "第3款确立常务委员会公报文本的唯一标准文本地位。"⟩]
     conclusion := "法律公布后须及时在常委会公报、中国人大网及全国发行报纸三类载体刊载，且以常委会公报刊登文本为标准文本。"
     scopeNote := "仅限全国人大及其常委会通过的法律；行政法规与地方性法规标准文本另见第78、89条。" },
   [.npcscGazette, .npcWebsite, .nationalNewspaper]⟩

@[legal_model] def lawPublicationMediumTerms :
    LegalModel.EnumerationMapping lawPublicationMedia :=
  { entries := [
      ("全国人民代表大会常务委员会公报", [.npcscGazette]),
      ("中国人大网", [.npcWebsite]),
      ("在全国范围内发行的报纸", [.nationalNewspaper])
    ] }

@[legal_model] structure LawPromulgationOrderFacts where
  statesEnactingOrgan : FactStatus
  statesPassageDate : FactStatus
  statesEffectiveDate : FactStatus
  publishedInGazette : FactStatus
  publishedOnNpcWebsite : FactStatus
  publishedInNationalNewspaper : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art62OrderAndStandardText :
    LegalModel (LawPromulgationOrderFacts → LawPublicationMedium → FactStatus × Bool) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 62) "1"
       "签署公布法律的主席令载明该法律的制定机关、通过和施行日期。"
     methods := [.literal, .systematic]
     supporting := [⟨lawPublicationMedia.reading.source, .relatedProvision, "第2款规定三类刊载载体。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 62) "3"
         "在常务委员会公报上刊登的法律文本为标准文本。",
         .relatedProvision, "第3款规定常委会公报文本为标准文本。"⟩]
     conclusion := "第一分量核验主席令三项法定载明要素及三大载体完整刊载；第二分量判定所选载体是否为唯一标准文本（仅常委会公报）。"
     scopeNote := "网络版与报纸文本用于公开传播，文字分歧时以常委会公报为准。"
     externalFacts := ["主席令载明要素完整度及三类载体刊载情况。"] },
   fun f m =>
     let ok := FactStatus.all [f.statesEnactingOrgan, f.statesPassageDate, f.statesEffectiveDate,
       f.publishedInGazette, f.publishedOnNpcWebsite, f.publishedInNationalNewspaper]
     (ok, m == .npcscGazette)⟩

theorem art62_only_npcsc_gazette_is_standard_text (f : LawPromulgationOrderFacts)
    (m : LawPublicationMedium) :
    (art62OrderAndStandardText.expected f m).2 = true ↔ m = .npcscGazette := by
  cases m <;> simp [art62OrderAndStandardText]

/-! ## 第63条：法律修改与废止程序、新文本公布及废止主席令例外 -/

@[legal_model] structure LawAmendmentRepealFacts where
  followedChapter2Procedure : FactStatus
  isAmendment : Bool
  publishedNewConsolidatedText : FactStatus
  isRepeal : Bool
  repealedByAnotherLaw : Bool
  repealPromulgatedByPresidentialOrder : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art63AmendmentAndRepeal : LegalModel (LawAmendmentRepealFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 63) "1"
       "法律的修改和废止程序，适用本章的有关规定。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨legislationFamily.source .amended2023 (.ordinary 63) "2"
         "法律被修改的，应当公布新的法律文本。",
         .relatedProvision, "第2款设定修改后公布新法律文本的义务。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 63) "3"
         "法律被废止的，除由其他法律规定废止该法律的以外，由国家主席签署主席令予以公布。",
         .relatedProvision, "第3款规定单独废止须主席令公布，由其他法律规定废止的除外。"⟩]
     conclusion := "修废均须适用第二章有关程序；修改后必须公布新文本；废止须由国家主席签署主席令公布，但由其他法律直接规定废止的除外。"
     scopeNote := "由其他法律附则宣布废止旧法时，旧法废止随新法主席令一并生效，无须另签废止主席令。"
     externalFacts := ["第二章程序合规、修改后新文本公布、废止方式及主席令公布情况。"] },
   fun f =>
     let amendGate := if f.isAmendment then f.publishedNewConsolidatedText else .established
     let repealGate :=
       if f.isRepeal then
         if f.repealedByAnotherLaw then .established else f.repealPromulgatedByPresidentialOrder
       else .established
     FactStatus.all [f.followedChapter2Procedure, amendGate, repealGate]⟩

theorem art63_standalone_repeal_requires_order_but_superseding_law_exempts :
    art63AmendmentAndRepeal.expected ⟨.established, false, .negated, true, false, .negated⟩ = .negated ∧
    art63AmendmentAndRepeal.expected ⟨.established, false, .negated, true, true, .negated⟩ = .established ∧
    art63AmendmentAndRepeal.expected ⟨.established, true, .negated, false, false, .negated⟩ = .negated := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 第64条：法律草案与其他法律不一致的说明与处理意见 -/

@[legal_model] structure CrossLawConsistencyFacts where
  inconsistentWithOtherLaw : Bool
  sponsorExplainedAndProposedHandling : FactStatus
  simultaneousAmendRepealNecessary : Bool
  simultaneousBillSubmitted : FactStatus
  committeeFoundNeedToAmendOtherLaw : Bool
  committeeProposedHandling : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art64CrossLawConsistency : LegalModel (CrossLawConsistencyFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 64) "1"
       "法律草案与其他法律相关规定不一致的，提案人应当予以说明并提出处理意见，必要时应当同时提出修改或者废止其他法律相关规定的议案。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 64) "2"
       "宪法和法律委员会、有关的专门委员会审议法律案时，认为需要修改或者废止其他法律相关规定的，应当提出处理意见。",
       .relatedProvision, "第2款规定审议委员会提出同步修废处理意见的义务。"⟩]
     conclusion := "存在跨法不一致时提案人必须说明并提处理意见，必要时须同步提出修废议案；审议委员会认为需修废其他法律时亦应提出处理意见。"
     scopeNote := "本条系立法阶段预防跨法冲突的程序义务；生效后冲突裁决见第103至106条。"
     externalFacts := ["是否存在不一致、是否必要同步修废及提案人与委员会处理意见提交状态。"] },
   fun f =>
     let sponsorGate :=
       if f.inconsistentWithOtherLaw then
         f.sponsorExplainedAndProposedHandling.and
           (if f.simultaneousAmendRepealNecessary then f.simultaneousBillSubmitted else .established)
       else .established
     let committeeGate :=
       if f.committeeFoundNeedToAmendOtherLaw then f.committeeProposedHandling else .established
     sponsorGate.and committeeGate⟩

theorem art64_inconsistency_triggers_explanation_and_necessary_bill (c : FactStatus) :
    art64CrossLawConsistency.expected ⟨true, .negated, false, .negated, false, c⟩ = .negated ∧
    art64CrossLawConsistency.expected ⟨true, .established, true, .negated, false, c⟩ = .negated := by
  cases c <;> decide

/-! ## 第65条：法律结构层级、序号体例、题注与立法技术规范 -/

@[legal_model, legal_non_action] inductive StatutoryUnitLevel where
  | book
  | chapter
  | sectionUnit
  | article
  | paragraph
  | item
  | subitem
  deriving DecidableEq, Repr

@[legal_model] def statutoryUnitLevels : LegalModel (List StatutoryUnitLevel) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 65) "1"
       "法律根据内容需要，可以分编、章、节、条、款、项、目。"
     methods := [.literal]
     conclusion := "法律体例自高至低分为编、章、节、条、款、项、目七个层级。"
     scopeNote := "具体法律根据内容需要选用部分或全部层级。" },
   [.book, .chapter, .sectionUnit, .article, .paragraph, .item, .subitem]⟩

@[legal_model] def statutoryUnitLevelTerms : LegalModel.EnumerationMapping statutoryUnitLevels :=
  { entries := [
      ("编", [.book]),
      ("章", [.chapter]),
      ("节", [.sectionUnit]),
      ("条", [.article]),
      ("款", [.paragraph]),
      ("项", [.item]),
      ("目", [.subitem])
    ] }

@[legal_model, legal_non_action] inductive UnitNumberingStyle where
  | chineseNumeral
  | unnumbered
  | parenthesizedChineseNumeral
  | arabicNumeral
  deriving DecidableEq, Repr

@[legal_model] def unitNumberingStyles : LegalModel (List UnitNumberingStyle) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 65) "2"
       "编、章、节、条的序号用中文数字依次表述，款不编序号，项的序号用中文数字加括号依次表述，目的序号用阿拉伯数字依次表述。"
     methods := [.literal]
     conclusion := "编章节条用中文数字，款不编序号，项用中文数字加括号，目用阿拉伯数字。"
     scopeNote := "规范体例统一性，亦是仓库解析器识别条款项号的法定依据。" },
   [.chineseNumeral, .unnumbered, .parenthesizedChineseNumeral, .arabicNumeral]⟩

@[legal_model] def unitNumberingStyleTerms : LegalModel.EnumerationMapping unitNumberingStyles :=
  { entries := [
      ("中文数字依次表述", [.chineseNumeral]),
      ("不编序号", [.unnumbered]),
      ("中文数字加括号依次表述", [.parenthesizedChineseNumeral]),
      ("阿拉伯数字依次表述", [.arabicNumeral])
    ] }

@[legal_model] structure TitleNoteFacts where
  statesEnactingOrganAndPassageDate : FactStatus
  hasBeenAmended : Bool
  listsAmendingOrgansAndDatesInOrder : FactStatus
  deriving DecidableEq, Repr

/-- 第65条：返回各结构层级对应的法定编号体例及题注合规状态。 -/
@[legal_model] def art65StructureAndTitleNote :
    LegalModel (StatutoryUnitLevel → TitleNoteFacts → UnitNumberingStyle × FactStatus) :=
  ⟨{ source := unitNumberingStyles.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨statutoryUnitLevels.reading.source, .relatedProvision, "第1款列明七级体例。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 65) "3"
         "法律标题的题注应当载明制定机关、通过日期。经过修改的法律，应当依次载明修改机关、修改日期。",
         .relatedProvision, "第3款规定题注载明制定与历次修改信息。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 65) "4"
         "全国人民代表大会常务委员会工作机构编制立法技术规范。",
         .relatedProvision, "第4款规定常委会工作机构编制立法技术规范。"⟩]
     conclusion := "精确映射七级体例与四种序号体例，并核验题注载明制定机关/通过日期及修法后历次修改机关/修改日期。"
     scopeNote := "第4款沿革见 LegislativeTechnicalStandards。"
     externalFacts := ["法律是否经过修改及题注载明要素完整度。"] },
   fun lvl note =>
     let style := match lvl with
       | .book | .chapter | .sectionUnit | .article => .chineseNumeral
       | .paragraph => .unnumbered
       | .item => .parenthesizedChineseNumeral
       | .subitem => .arabicNumeral
     let noteOk := note.statesEnactingOrganAndPassageDate.and
       (if note.hasBeenAmended then note.listsAmendingOrgansAndDatesInOrder else .established)
     (style, noteOk)⟩

theorem art65_numbering_styles_exact (n : TitleNoteFacts) :
    (art65StructureAndTitleNote.expected .article n).1 = .chineseNumeral ∧
    (art65StructureAndTitleNote.expected .paragraph n).1 = .unnumbered ∧
    (art65StructureAndTitleNote.expected .item n).1 = .parenthesizedChineseNumeral ∧
    (art65StructureAndTitleNote.expected .subitem n).1 = .arabicNumeral := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 第66条：配套具体规定一年公历期限与逾期向常委会说明义务（`TimePeriod` 公历年） -/

@[legal_model] structure CompanionRuleDeadlineInput where
  lawEffectiveDate : Ymd
  enactedOrCheckDate : Ymd
  statutoryOverrideDeadline : Option Ymd
  companionRuleEnacted : Bool
  explainedToNpcsc : FactStatus
  deriving DecidableEq, Repr

/-- 第66条：法律明确要求有关国家机关对专门事项作出配套具体规定的，默认自法律施行之日起一年内
（`Ymd.addYearsClamped? 1`）作出，法律另有期限规定的从其规定；未能按期作出的，应当向全国人大常委会说明情况。 -/
@[legal_model] def art66CompanionRuleCompliance :
    LegalModel (CompanionRuleDeadlineInput → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 66) "1"
       "法律规定明确要求有关国家机关对专门事项作出配套的具体规定的，有关国家机关应当自法律施行之日起一年内作出规定，法律对配套的具体规定制定期限另有规定的，从其规定。有关国家机关未能在期限内作出配套的具体规定的，应当向全国人民代表大会常务委员会说明情况。"
     methods := [.literal]
     conclusion := "有法定特别期限时以特别期限为准，否则自法律施行日起加一个公历年（无对应日取月末）为默认届满日；期内作出即合规，逾期未作出须向全国人大常委会说明情况。"
     scopeNote := "采用公历年精确计算；日期无效或倒序保留未决。向常委会说明情况不免除后续继续制定的实体职责。"
     assumptions := ["含周年当日，不作法定节假日顺延调整。"]
     externalFacts := ["法律施行日、核查日或配套规定出台日、法律是否另有期限、是否已出台及是否已向全国人大常委会说明。"] },
   fun i =>
     let deadline? := match i.statutoryOverrideDeadline with
       | some d => if d.valid then some d else none
       | none => i.lawEffectiveDate.addYearsClamped? 1
     if !i.enactedOrCheckDate.valid || !i.lawEffectiveDate.valid || i.enactedOrCheckDate.lt i.lawEffectiveDate then
       .undetermined
     else
       match deadline? with
       | none => .undetermined
       | some lim =>
         if i.enactedOrCheckDate.le lim then
           if i.companionRuleEnacted then .established else .undetermined
         else
           if i.companionRuleEnacted then i.explainedToNpcsc else i.explainedToNpcsc⟩

theorem art66_overdue_without_explanation_fails (eff chk lim : Ymd)
    (heff : eff.valid = true) (hchk : chk.valid = true) (hord : chk.lt eff = false)
    (hadd : eff.addYearsClamped? 1 = some lim) (hlate : chk.le lim = false) (enacted : Bool) :
    art66CompanionRuleCompliance.expected ⟨eff, chk, none, enacted, .negated⟩ = .negated := by
  cases enacted <;> simp [art66CompanionRuleCompliance, heff, hchk, hord, hadd, hlate]

-- 2024-02-29 施行，默认一年届满日钳位为 2025-02-28；2025-02-28 出台合规，2025-03-01 未说明即不合规。
example : art66CompanionRuleCompliance.expected ⟨⟨2024, 2, 29⟩, ⟨2025, 2, 28⟩, none, true, .negated⟩ = .established ∧
    art66CompanionRuleCompliance.expected ⟨⟨2024, 2, 29⟩, ⟨2025, 3, 1⟩, none, false, .negated⟩ = .negated ∧
    art66CompanionRuleCompliance.expected ⟨⟨2024, 2, 29⟩, ⟨2025, 3, 1⟩, none, false, .established⟩ = .established := by decide

/-! ## 第67至71条：立法后评估、有关法律问题决定、法律询问答复、基层立法联系点与立法宣传 -/

@[legal_model] structure PostEvaluationFacts where
  conductedBySpecialCommitteeOrWorkingBody : FactStatus
  evaluationConducted : Bool
  reportedToNpcsc : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art67PostLegislativeEvaluation : LegalModel (PostEvaluationFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 67) "1"
       "全国人民代表大会有关的专门委员会、常务委员会工作机构可以组织对有关法律或者法律中有关规定进行立法后评估。评估情况应当向常务委员会报告。"
     methods := [.literal]
     conclusion := "组织立法后评估属裁量权（“可以”），但开展评估须主体适格且评估情况必须向常委会报告。"
     scopeNote := "未组织评估不违反本条。"
     externalFacts := ["是否开展立法后评估、组织主体及是否向常委会报告。"] },
   fun f =>
     if f.evaluationConducted then f.conductedBySpecialCommitteeOrWorkingBody.and f.reportedToNpcsc
     else .established⟩

theorem art67_conducted_evaluation_must_report (org : FactStatus) :
    art67PostLegislativeEvaluation.expected ⟨org, true, .negated⟩ = .negated ∧
    art67PostLegislativeEvaluation.expected ⟨org, false, .negated⟩ = .established := by
  cases org <;> decide

@[legal_model] def art68LegalIssueDecisionApplicability :
    LegalModel (OrgId → FactStatus → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 68) "1"
       "全国人民代表大会及其常务委员会作出有关法律问题的决定，适用本法的有关规定。"
     methods := [.literal]
     conclusion := "全国人大或其常委会作出有关法律问题的决定，须适用本法有关规定（包括通过、公布及施行日期要求）。"
     scopeNote := "其他机关的决议决定不适用本条。"
     externalFacts := ["决定机关身份及是否适用本法有关规定。"] },
   fun actor appliedRelevantProvisions =>
     (FactStatus.ofBool (actor == npcOrgId || actor == npcscOrgId)).and appliedRelevantProvisions⟩

theorem art68_applies_to_npc_and_npcsc_decisions :
    art68LegalIssueDecisionApplicability.expected npcOrgId .established = .established ∧
    art68LegalIssueDecisionApplicability.expected npcscOrgId .established = .established ∧
    art68LegalIssueDecisionApplicability.expected stateCouncilOrgId .established = .negated := by
  exact ⟨rfl, rfl, rfl⟩

@[legal_model] structure LegalInquiryReplyFacts where
  repliedByNpcscWorkingBody : FactStatus
  specificQuestionInquiry : FactStatus
  filedWithNpcsc : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art69LegalInquiryReply : LegalModel (LegalInquiryReplyFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 69) "1"
       "全国人民代表大会常务委员会工作机构可以对有关具体问题的法律询问进行研究予以答复，并报常务委员会备案。"
     methods := [.literal]
     conclusion := "常委会工作机构研究答复具体法律询问须报常务委员会备案；其效力不同于第48、53条常委会法律解释。"
     scopeNote := "仅核对工作机构答复具体询问并报常委会备案的程序要件。"
     externalFacts := ["答复主体、是否属具体问题法律询问及是否报常委会备案。"] },
   fun f => FactStatus.all [f.repliedByNpcscWorkingBody, f.specificQuestionInquiry, f.filedWithNpcsc]⟩

theorem art69_reply_must_be_filed_with_npcsc (w q : FactStatus) :
    art69LegalInquiryReply.expected ⟨w, q, .negated⟩ = .negated := by
  cases w <;> cases q <;> decide

@[legal_model] structure GrassrootsOutreachFacts where
  establishedByWorkingBody : FactStatus
  actualNeedPresent : FactStatus
  gathersGrassrootsOpinions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art70GrassrootsOutreachOffice :
    LegalModel (GrassrootsOutreachFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 70) "1"
       "全国人民代表大会常务委员会工作机构根据实际需要设立基层立法联系点，深入听取基层群众和有关方面对法律草案和立法工作的意见。"
     methods := [.literal]
     conclusion := "全国人大常委会工作机构根据实际需要设立基层立法联系点，用于深入听取基层群众和有关方面对法律草案和立法工作的意见。"
     scopeNote := "地方人大常委会设立基层立法联系点另见第90条。"
     externalFacts := ["设立主体、实际需要及基层听取意见职能落实情况。"] },
   fun f => FactStatus.all [f.establishedByWorkingBody, f.actualNeedPresent, f.gathersGrassrootsOpinions]⟩

theorem art70_outreach_office_conjunction (e n g : FactStatus) :
    art70GrassrootsOutreachOffice.expected ⟨e, n, g⟩ = .established ↔
      e = .established ∧ n = .established ∧ g = .established := by
  cases e <;> cases n <;> cases g <;> decide

@[legal_model] structure LegislativePublicityFacts where
  conductedByWorkingBody : FactStatus
  publishesLegislativeInfo : FactStatus
  introducesAndRespondsToConcerns : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art71LegislativePublicity : LegalModel (LegislativePublicityFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 71) "1"
       "全国人民代表大会常务委员会工作机构加强立法宣传工作，通过多种形式发布立法信息、介绍情况、回应关切。"
     methods := [.literal]
     conclusion := "全国人大常委会工作机构负有加强立法宣传、发布立法信息、介绍情况与回应关切的法定职责。"
     scopeNote := "不替代第62条规定的法定公报刊载义务。"
     externalFacts := ["宣传实施主体、信息发布及介绍情况回应关切落实状态。"] },
   fun f => FactStatus.all [f.conductedByWorkingBody, f.publishesLegislativeInfo,
     f.introducesAndRespondsToConcerns]⟩

theorem art71_publicity_conjunction (c p r : FactStatus) :
    art71LegislativePublicity.expected ⟨c, p, r⟩ = .established ↔
      c = .established ∧ p = .established ∧ r = .established := by
  cases c <;> cases p <;> cases r <;> decide

end CnLaw.Semantics.Constitutional.LegislationLaw.SupportingAndTechnical
