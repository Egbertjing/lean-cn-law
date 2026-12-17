-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Tender.Panel
namespace RuleGauge.Tender

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Conduct where
  | privateContact | inconsistentOutside51 | bias | subjectiveCollaboration
  | disruptiveAbsence | copyRecords | otherBreach
  deriving DecidableEq, Repr

@[legal_model] def voidsOpinion : Conduct → Bool
  | .copyRecords | .otherBreach => false
  | _ => true

@[legal_model] def prohibited (acts : List Conduct) := !acts.isEmpty

/-- Art. 62 only. Additional rules on experts can independently bar payment. -/
@[legal_model] def noHonorariumOrTravel (acts : List Conduct) := acts.any voidsOpinion

@[legal_model] def commonGround67 (wrongComposition unlawfulInfluence impl75 : Bool) (acts : List Conduct) :=
  wrongComposition || acts.any voidsOpinion || unlawfulInfluence || impl75

@[legal_model] def mayReconstitute (ground invalidated performed : Bool) := ground && invalidated && !performed

@[legal_model] def cleanReplacements (violators incoming : List Nat) :=
  incoming.all (fun i => !(violators.contains i))

theorem barOnReentry (violators incoming : List Nat) :
    cleanReplacements violators incoming = true ↔ ∀ i ∈ incoming, i ∉ violators := by
  simp [cleanReplacements]

theorem banNotAutomaticInvalidity :
    prohibited [.copyRecords] = true ∧ noHonorariumOrTravel [.copyRecords] = false ∧
    commonGround67 false false false [.copyRecords] = false := by decide +kernel

theorem performedCloses67 (g i : Bool) : mayReconstitute g i true = false := by
  simp [mayReconstitute]

@[legal_model] structure ScoreFault where
  totalMismatch : Bool
  outsideRange : Bool
  objectiveMismatch : Bool
  panelFoundExtreme : Bool
  deriving Repr, DecidableEq

@[legal_model] def reviewGround (x : ScoreFault) :=
  x.totalMismatch || x.outsideRange || x.objectiveMismatch || x.panelFoundExtreme

/-- Integer scores scaled to the same unit. Each triple is value, inclusive
    lower and upper bounds supplied from the published schedule. -/
@[legal_model] def scoreFaults (entries : List (Nat × Nat × Nat)) (reported : Nat)
    (objective : List Nat) (panelFoundExtreme : Bool) : ScoreFault :=
  ⟨(entries.map Prod.fst).sum != reported, entries.any (fun (v,l,m) => v < l || v > m),
    match objective with
    | [] => false
    | v::rest => rest.any (fun w => w != v),
    panelFoundExtreme⟩

theorem positiveFloor (v l m : Nat) (low : v < l) :
    (scoreFaults [(v,l,m)] v [] false).outsideRange = true := by
  simp [scoreFaults, low]

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Recheck where
  | locked | amendRecord | requireOriginal | mayCallOriginal | verifyEvidence
  deriving DecidableEq, Repr

/-- A challenge alleges one of the four grounds. An allegation is not a
    finding by the buyer. A finding takes precedence over the option. -/
@[legal_model] def recheck (signed established allegation : Bool) : Recheck :=
  if established then (if signed then .requireOriginal else .amendRecord)
  else if allegation then (if signed then .mayCallOriginal else .verifyEvidence)
  else .locked

/-- The decision to invite the original panel is distinct from execution.
    GPR 44 applies to a lawful re-evaluation even if the result is unchanged. -/
@[legal_model] def organised (action : Recheck) (actuallyHeld : Bool) :=
  actuallyHeld && (action == .requireOriginal || action == .mayCallOriginal)

@[legal_model] def explicitReport64 (action : Recheck) (held changed : Bool) :=
  organised action held && changed

@[legal_model] def reportAfter (action : Recheck) (held changed : Bool) :=
  organised action held || explicitReport64 action held changed

theorem combinedReport (action : Recheck) (held changed : Bool) :
    reportAfter action held changed = organised action held := by
  unfold reportAfter explicitReport64
  cases organised action held <;> rfl

theorem unchangedStillReported (a : Recheck) (held : Bool) (h : organised a held = true) :
    explicitReport64 a held false = false ∧ reportAfter a held false = true := by
  simp [explicitReport64, combinedReport, h]

theorem mereRequestNoReport (change : Bool) :
    reportAfter .mayCallOriginal false change = false := rfl

theorem signedNoDirectAmendment (g b : Bool) : recheck true g b ≠ .amendRecord := by
  cases g <;> cases b <;> decide

theorem challengeNotFinding :
    recheck true false true = .mayCallOriginal ∧
    recheck true true true = .requireOriginal := by decide +kernel

theorem changedReassessment (g challenge : Bool) (h : g || challenge) :
    reportAfter (recheck true g challenge) true true = true := by
  cases g <;> cases challenge <;> simp_all [recheck, reportAfter, organised]

@[legal_model] def stopForFile (ambiguous major blocks mandatory : Bool) :=
  ((ambiguous || major) && blocks) || mandatory

@[legal_auxiliary "程序的中间状态或计算结果标签，实际条件见返回该类型的判断函数。"]
inductive Next where
  | stopCommunicateRecord | amendAndRestart | sendForConflictReview
  | considerNewPanel | handleInvalidity | checkScores (decision : Recheck)
  deriving DecidableEq, Repr

@[legal_model] structure ReviewFacts where
  fileBlock : Bool
  fileConfirmed : Bool
  ground67 : Bool
  resultInvalid : Bool
  contractPerformed : Bool
  signed : Bool
  faults : ScoreFault
  challenge64 : Bool
  deriving Repr

/-- Conservative triage. Articles 64 and 67 do not by themselves prescribe
    a priority between a mandatory original panel and barred prior members. -/
@[legal_model] def next (x : ReviewFacts) : Next :=
  if x.fileBlock then
    if x.fileConfirmed then .amendAndRestart else .stopCommunicateRecord
  else if x.resultInvalid then
    if x.signed && reviewGround x.faults && x.ground67 then .sendForConflictReview
    else if mayReconstitute x.ground67 true x.contractPerformed then .considerNewPanel
    else .handleInvalidity
  else .checkScores (recheck x.signed (reviewGround x.faults) x.challenge64)

theorem performedNeverRebuild (x : ReviewFacts) (h : x.contractPerformed = true) :
    next x ≠ .considerNewPanel := by
  simp [next, mayReconstitute, h]
  intro bad
  split at bad
  · split at bad <;> contradiction
  · split at bad
    · split at bad <;> contradiction
    · contradiction

theorem hardStop (x : ReviewFacts) (h : x.fileBlock = true) (a : Recheck) :
    next x ≠ .checkScores a := by
  unfold next
  simp [h]
  split <;> simp

theorem blockedOriginal (original violators : List Nat) (i : Nat)
    (inOld : i ∈ original) (barred : i ∈ violators) :
    ¬ ∃ incoming : List Nat, incoming.Perm original ∧ cleanReplacements violators incoming = true := by
  rintro ⟨incoming,perm,clean⟩
  exact (barOnReentry _ _).mp clean i (perm.mem_iff.mpr inOld) barred

theorem overlappingGrounds (completed complaint : Bool) :
    next ⟨false,false,true,true,completed,true,
      scoreFaults [(4,0,5),(3,0,5)] 8 [1,1] false,complaint⟩ = .sendForConflictReview := by
  rfl

end RuleGauge.Tender

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Tender.Review

@[legal_model] def ruleMOF87062 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 62, "条文"⟩,
      "评标委员会及其成员不得有下列行为：（一）确定参与评标至评标结束前私自接触投标人；（二）接受投标人提出的与投标文件不一致的澄清或者说明，本办法第五十一条规定的情形除外；（三）违反评标纪律发表倾向性意见或者征询采购人的倾向性意见；（四）对需要专业判断的主观评审因素协商评分；（五）在评标过程中擅离职守，影响评标程序正常进行的；（六）记录、复制或者带走任何评标资料；（七）其他不遵守评标纪律的行为。评标委员会成员有前款第一至五项行为之一的，其评审意见无效，并不得获取评审劳务报酬和报销异地评审差旅费。"⟩
    methods := [.literal, .systematic]
    conclusion := "七类违纪与前五项后果分离"
    scopeNote := "仅剩判断：意见是否\"倾向性\"、评审因素是否属\"需要专业判断的主观评审因素\"、擅离职守是否\"影响评标程序正常进行\"；其他法规的后果另查" }
  (
    @RuleGauge.Tender.voidsOpinion,
    @RuleGauge.Tender.prohibited,
    @RuleGauge.Tender.noHonorariumOrTravel)

@[legal_model] def ruleMOF87067 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 67, "条文"⟩,
      "评标委员会或者其成员存在下列情形导致评标结果无效的，采购人、采购代理机构可以重新组建评标委员会进行评标，并书面报告本级财政部门，但采购合同已经履行的除外：（一）评标委员会组成不符合本办法规定的；（二）有本办法第六十二条第一至五项情形的；（三）评标委员会及其成员独立评标受到非法干预的；（四）有政府采购法实施条例第七十五条规定的违法行为的。有违法违规行为的原评标委员会成员不得参加重新组建的评标委员会。"⟩
    methods := [.literal, .systematic]
    conclusion := "重组许可和人员禁入及冲突筛查"
    scopeNote := "仅剩判断：所列情形是否\"导致\"评标结果无效、独立评标是否受到\"非法干预\"" }
  (
    @RuleGauge.Tender.commonGround67,
    @RuleGauge.Tender.mayReconstitute,
    @RuleGauge.Tender.cleanReplacements)

@[legal_model] def ruleMOF87064 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 64, "条文"⟩,
      "评标结果汇总完成后，除下列情形外，任何人不得修改评标结果：（一）分值汇总计算错误的；（二）分项评分超出评分标准范围的；（三）评标委员会成员对客观评审因素评分不一致的；（四）经评标委员会认定评分畸高、畸低的。评标报告签署前，经复核发现存在以上情形之一的，评标委员会应当当场修改评标结果，并在评标报告中记载；评标报告签署后，采购人或者采购代理机构发现存在以上情形之一的，应当组织原评标委员会进行重新评审，重新评审改变评标结果的，书面报告本级财政部门。投标人对本条第一款情形提出质疑的，采购人或者采购代理机构可以组织原评标委员会进行重新评审，重新评审改变评标结果的，应当书面报告本级财政部门。"⟩
    methods := [.literal, .systematic]
    conclusion := "四种异常与签字前后及报告区分"
    scopeNote := "仅剩判断：评分是否\"畸高、畸低\"（评标委员会认定）" }
  (
    @RuleGauge.Tender.reviewGround,
    @RuleGauge.Tender.scoreFaults,
    @RuleGauge.Tender.recheck,
    @RuleGauge.Tender.organised,
    @RuleGauge.Tender.explicitReport64,
    @RuleGauge.Tender.reportAfter)

@[legal_model] def ruleMOF87065 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 65, "条文"⟩,
      "评标委员会发现招标文件存在歧义、重大缺陷导致评标工作无法进行，或者招标文件内容违反国家有关强制性规定的，应当停止评标工作，与采购人或者采购代理机构沟通并作书面记录。采购人或者采购代理机构确认后，应当修改招标文件，重新组织采购活动。"⟩
    methods := [.literal, .systematic]
    conclusion := "评标中发现文件歧义重大缺陷或违反强制性规定即停评、沟通并记录；采购人或代理机构确认后修改文件重新组织采购，与其他同时成立的事由并存时不丢；未确认时停在沟通记录"
    scopeNote := "仅剩判断：招标文件是否存在\"歧义、重大缺陷\"并\"导致评标工作无法进行\"、是否违反强制性规定、采购人是否确认；重新组织采购活动是否允许经批准改方式未明，本模型按修改后重招（解释选择）；采购人不予确认时如何继续未规定"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 67, "条文"⟩,
      "评标委员会或者其成员存在下列情形导致评标结果无效的，采购人、采购代理机构可以重新组建评标委员会进行评标，并书面报告本级财政部门，但采购合同已经履行的除外：（一）评标委员会组成不符合本办法规定的；（二）有本办法第六十二条第一至五项情形的；（三）评标委员会及其成员独立评标受到非法干预的；（四）有政府采购法实施条例第七十五条规定的违法行为的。有违法违规行为的原评标委员会成员不得参加重新组建的评标委员会。"⟩, .relatedProvision, "重组许可和人员禁入及冲突筛查"⟩] }
  (
    @RuleGauge.Tender.stopForFile,
    @RuleGauge.Tender.next)

end RuleGauge.Sources.Tender.Review
