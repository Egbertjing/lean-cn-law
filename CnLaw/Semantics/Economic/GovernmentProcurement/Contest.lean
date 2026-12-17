-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Contest.Inspection

/-! The public route starts with challenge and admission. Allegations,
verified facts, the effect of a decision and the supplier penalty are
distinct. Dates here are day indices except the explicit dateYMD. -/
namespace RuleGauge.Contest

@[legal_model] structure CaseFile where
  calendar : Calendar
  procedureDateYMD : Nat
  complaint : Complaint
  cure : Cure
  evidence : Evidence
  subject : Subject
  phase : Phase
  impact : Impact
  alternatives : Alternatives
  loss : Bool
  deriving Repr

@[legal_auxiliary "程序的中间状态或计算结果标签，实际条件见返回该类型的判断函数。"]
inductive Result where
  | outsideVersion | checkSubject | intakeOnly (state : Admission)
  | processed (d : Disposal)
  deriving Repr, DecidableEq

/-- One subject per record. New issues justified by a reply can require
a separate characterization, so no automatic substitution of subject. -/
@[legal_model] def run (f : CaseFile) : Result :=
  if !order94InForce f.procedureDateYMD then .outsideVersion
  else if f.complaint.prior.event.subject ≠ f.subject then .checkSubject
  else
    let state := intake f.calendar f.complaint f.cure
    if state ≠ .accept then .intakeOnly state
    else .processed (dispose f.evidence f.subject f.phase f.impact f.alternatives f.loss)

theorem decision_gate (f : CaseFile) (d : Disposal) (h : run f = .processed d) :
    order94InForce f.procedureDateYMD = true ∧ f.complaint.prior.event.subject = f.subject ∧
    intake f.calendar f.complaint f.cure = .accept ∧
    d = dispose f.evidence f.subject f.phase f.impact f.alternatives f.loss := by
  simp only [run] at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  simp_all

theorem relief_requires_prior (f : CaseFile) (out : Outcome)
    (h : run f = .processed (.upheld out)) :
    challenge f.calendar f.complaint.prior .review false = .proceed ∧
    f.evidence.findings = some true ∧ malicious f.evidence.abuse = false ∧
    out = resolve f.subject f.phase f.impact f.alternatives f.loss := by
  obtain ⟨_,_,ok,e⟩ := decision_gate f _ h
  obtain ⟨_,clean,facts,answer⟩ := upheld_gate _ _ _ _ _ _ _ e.symm
  exact ⟨(intake_gate ok).1,facts,clean,answer⟩

theorem relief_precludes_substitution (f : CaseFile) (out : Outcome)
    (h : run f = .processed (.upheld out)) (docs : f.subject = .documents) :
    out.replaces ≠ true := by
  rw [(relief_requires_prior f out h).2.2.2,docs]
  exact documents_never_replace _ _ _ _

/-- Diagnostic only: Art.20 admits answer-based issues beyond the literal
set of issues. Record the interpretive difference from Reg.55. -/
@[legal_model] def replyExtension (z : Complaint) : Bool :=
  z.hasAnswer && withinScope z.prior.issues z.answerIssues z.issues &&
    !withinScope z.prior.issues [] z.issues

theorem extension_witness (z : Complaint) (h : replyExtension z = true) :
    ∃ n ∈ z.issues, n ∉ z.prior.issues ∧ n ∈ z.answerIssues := by
  simp only [replyExtension,Bool.and_eq_true,Bool.not_eq_true'] at h
  have allow := (scope_iff ..).mp h.1.2
  have absent : ∃ n ∈ z.issues, n ∉ z.prior.issues := by
    have denied : withinScope z.prior.issues [] z.issues ≠ true := by
      rw [h.2]
      decide
    simpa [scope_iff] using denied
  obtain ⟨n,mem,new⟩ := absent
  exact ⟨n,mem,new,(allow n mem).resolve_left new⟩

/-- Proposed audit safeguard: retain reasons and surface simultaneous
process grounds instead of picking the first branch silently. -/
@[legal_model] def reviewReasons (e : Evidence) : Bool × Bool := (e.withdrawalWritten,rejectGround e)

theorem overlap_visible (e : Evidence) (s : Subject) (p : Phase)
    (i : Impact) (a : Alternatives) (loss : Bool) :
    dispose e s p i a loss = .concurrentGrounds ↔ reviewReasons e = (true,true) := by
  unfold dispose reviewReasons
  split <;> split <;> simp_all
  split <;> simp_all

end RuleGauge.Contest

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Contest

@[legal_model] def ruleMOF94019 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 19, "条文"⟩,
      "投诉人应当根据本办法第七条第二款规定的信息内容，并按照其规定的方式提起投诉。投诉人提起投诉应当符合下列条件：（一）提起投诉前已依法进行质疑；（二）投诉书内容符合本办法的规定；（三）在投诉有效期限内提起投诉；（四）同一投诉事项未经财政部门投诉处理；（五）财政部规定的其他条件。"⟩
    methods := [.literal, .systematic]
    conclusion := "依法质疑时限同一事项未经处理；未依法质疑只认主体不符、逾期；同环节重复质疑交人工核（verifyRepeated）；第（五）项财政部规定的其他条件作外部条件列表（截至2026-12-13为空）"
    scopeNote := "仅剩判断：质疑函形式缺陷或更早知情是否构成未依法质疑、同一投诉事项是否已经处理、财库〔2007〕1号四（投诉事项处于保密阶段的须提供信息来源或有效证据，否则为无效投诉事项）是否属第94号令第19条（五）所称\"财政部规定的其他条件\"、投诉事项是否处于保密阶段；第（五）项：截至核查日2026-12-13未查到第94号令施行后财政部另行规定的受理条件，编为外部条件列表mofOther94（默认空）；列表为空时第（五）项不增加任何要求，受理条件只剩前四项（empty_list_four_items、empty_list_intake、empty_list_accept_needs_four）；财政部一旦出台规定，把条件填进mofOther94（filled_list_bites）；查过：第94号令 https://www.mof.gov.cn/gp/xxgkml/tfs/201801/t20180102_2791702.htm ；中国政府采购网财政部文件栏全部15页目录 https://www.ccgp.gov.cn/zcfg/mof/index.htm （标题含投诉、质疑的只有财库〔2007〕1号 https://www.ccgp.gov.cn/zcfg/mof/201311/t20131113_3591922.htm ，标\"有效\"）；https://gks.mof.gov.cn/ztztz/zhengfucaigouguanli/ 全部21页目录（只有质疑函与投诉书范本 https://gks.mof.gov.cn/ztztz/zhengfucaigouguanli/201802/t20180201_2804588.htm ，属第（二）项）；财政部令第103号第十三批废止失效目录 https://tfs.mof.gov.cn/caizhengbuling/202002/t20200211_3468472.htm 与第114号第十四批 https://tfs.mof.gov.cn/caizhengbuling/202401/t20240125_3927222.htm 均未列财库〔2007〕1号（第103号列了第20号令与财库〔2007〕2号）；财库〔2007〕1号其余各项（非当事人、被投诉人不是采购人或代理机构、未经质疑、超期、非法定方式提出、超出质疑范围）第94号令第17—21条已有；其第四项按投诉事项逐项剔除，作候选另编（validIssues2007），不进默认列表"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 21, "条文"⟩,
      "财政部门收到投诉书后，应当在5个工作日内进行审查，审查后按照下列情况处理：（一）投诉书内容不符合本办法第十八条规定的，应当在收到投诉书5个工作日内一次性书面通知投诉人补正。补正通知应当载明需要补正的事项和合理的补正期限。未按照补正期限进行补正或者补正后仍不符合规定的，不予受理。（二）投诉不符合本办法第十九条规定条件的，应当在3个工作日内书面告知投诉人不予受理，并说明理由。（三）投诉不属于本部门管辖的，应当在3个工作日内书面告知投诉人向有管辖权的部门提起投诉。（四）投诉符合本办法第十八条、第十九条规定的，自收到投诉书之日起即为受理，并在收到投诉后8个工作日内向被投诉人和其他与投诉事项有关的当事人发出投诉答复通知书及投诉书副本。"⟩, .relatedProvision, "首次补正逾期拒绝管辖转向和受理"⟩,
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 31, "条文"⟩,
      "投诉人对采购文件提起的投诉事项，财政部门经查证属实的，应当认定投诉事项成立。经认定成立的投诉事项不影响采购结果的，继续开展采购活动；影响或者可能影响采购结果的，财政部门按照下列情况处理：（一）未确定中标或者成交供应商的，责令重新开展采购活动。（二）已确定中标或者成交供应商但尚未签订政府采购合同的，认定中标或者成交结果无效，责令重新开展采购活动。（三）政府采购合同已经签订但尚未履行的，撤销合同，责令重新开展采购活动。（四）政府采购合同已经履行，给他人造成损失的，相关当事人可依法提起诉讼，由责任人承担赔偿责任。"⟩, .relatedProvision, "文件投诉查实分阶段重启和赔偿途径"⟩,
      ⟨⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 32, "条文"⟩,
      "投诉人对采购过程或者采购结果提起的投诉事项，财政部门经查证属实的，应当认定投诉事项成立。经认定成立的投诉事项不影响采购结果的，继续开展采购活动；影响或者可能影响采购结果的，财政部门按照下列情况处理：（一）未确定中标或者成交供应商的，责令重新开展采购活动。（二）已确定中标或者成交供应商但尚未签订政府采购合同的，认定中标或者成交结果无效。合格供应商符合法定数量时，可以从合格的中标或者成交候选人中另行确定中标或者成交供应商的，应当要求采购人依法另行确定中标、成交供应商；否则责令重新开展采购活动。（三）政府采购合同已经签订但尚未履行的，撤销合同。合格供应商符合法定数量时，可以从合格的中标或者成交候选人中另行确定中标或者成交供应商的，应当要求采购人依法另行确定中标、成交供应商；否则责令重新开展采购活动。（四）政府采购合同已经履行，给他人造成损失的，相关当事人可依法提起诉讼,由责任人承担赔偿责任。投诉人对废标行为提起的投诉事项成立的，财政部门应当认定废标行为无效。"⟩, .relatedProvision, "过程结果投诉另定门槛及废标特别规则"⟩] }
  @RuleGauge.Contest.run

@[legal_model] def ruleMOF94020 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 20, "条文"⟩,
      "供应商投诉的事项不得超出已质疑事项的范围，但基于质疑答复内容提出的投诉事项除外。"⟩
    methods := [.literal, .systematic]
    conclusion := "答复内容衍生的新事项"
    scopeNote := "仅剩判断：新事项是否“基于质疑答复内容”提出；冲突：与实施条例第55条字面范围不一致（reg55_vs_order20）" }
  @RuleGauge.Contest.replyExtension

@[legal_model] def ruleMOF94030 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof94" "政府采购质疑和投诉办法", "2018-03-01", 30, "条文"⟩,
      "财政部门受理投诉后,投诉人书面申请撤回投诉的，财政部门应当终止投诉处理程序，并书面告知相关当事人。"⟩
    methods := [.literal, .systematic]
    conclusion := "受理后书面撤回与并存驳回事由"
    scopeNote := "仅剩判断：“相关当事人”的范围；撤回与驳回事由并存时不擅设先后（overlap_visible）" }
  @RuleGauge.Contest.reviewReasons

end RuleGauge.Sources.Contest
