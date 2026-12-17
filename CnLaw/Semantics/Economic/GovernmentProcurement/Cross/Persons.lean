-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.System

/-! ## 发现 5　评标委员会里同样不回避，采购人代表与评审专家后果不一

回避义务：GPL-012 覆盖"采购人员及相关人员"，第二款明确相关人员包括评标委员会组成人员；
GPR-009 列出利害关系。评标委员会由采购人代表和评审专家组成（MOF87-047），
评审专家对本单位项目只能以采购人代表身份参加（MOF87-047 第三款）。
后果：GPR-070 只写"采购人员"不回避：警告并处 2000–20000 元（Contest.publicAction）；
GPR-075 写"评审专家"不回避：2–5 万元、禁止评审、评审意见无效（Contest.expertAssessment）。
MOF87-062 第一款所列使意见无效的行为不含不回避；MOF87-067(4) 重组评标委员会只援引
GPR-075。采购人代表是否属于 GPR-070 的"采购人员"由外部认定，作为输入。 -/
namespace RuleGauge.Cross

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Seat where
  | rosterExpert | buyerRepresentative
  deriving DecidableEq, Repr

/-- 有 GPR-009 利害关系而未回避时，条文明文写出的后果。 -/
@[legal_model] structure Exposure where
  fine : Option Contest.Band
  opinionVoid : Bool
  barred : Bool
  deriving DecidableEq, Repr

@[legal_model] def conflicted : Contest.Relationship := { spouseOrLineal := true }

@[legal_model] def nonRecusal (s : Seat) (representativeIsStaff : Bool) : Exposure :=
  match s with
  | .rosterExpert =>
    let e := Contest.expertAssessment conflicted {}
    ⟨some (Contest.expertBand e.upperBand), e.invalidOpinion, e.prohibitReview⟩
  | .buyerRepresentative =>
    match representativeIsStaff, Contest.publicAction (.purchasingConflict false) false false false with
    | true, .warnFine b => ⟨some b, false, false⟩
    | _, _ => ⟨none, false, false⟩

theorem expert_exposure (i : Bool) :
    nonRecusal .rosterExpert i = ⟨some ⟨20000,50000⟩, true, true⟩ := by
  cases i <;> decide +kernel

/-- 不论采购人代表算不算"采购人员"：其意见不被明文认定无效、也不被禁评；
罚款上限（若适用）只到专家罚款的下限。 -/
theorem representative_exposure (i : Bool) :
    (nonRecusal .buyerRepresentative i).opinionVoid = false ∧
    (nonRecusal .buyerRepresentative i).barred = false ∧
    ∀ b, (nonRecusal .buyerRepresentative i).fine = some b → b.upper ≤ 20000 := by
  cases i <;> refine ⟨by decide +kernel, by decide +kernel, ?_⟩ <;> intro b hb
  · simp [nonRecusal] at hb
  · simp [nonRecusal, Contest.publicAction] at hb
    subst hb
    decide

/-- 同一个人（本单位的入库专家）在本单位项目上只能坐采购人代表席位：
同样的利害关系、同样不回避，后果取决于座位。 -/
theorem same_person_two_seats (i : Bool) :
    nonRecusal .rosterExpert i ≠ nonRecusal .buyerRepresentative i := by
  cases i <;> decide +kernel

end RuleGauge.Cross

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Cross.Persons

@[legal_model] def ruleGPR009 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 9, "条文"⟩,
      "在政府采购活动中，采购人员及相关人员与供应商有下列利害关系之一的，应当回避：（一）参加采购活动前3年内与供应商存在劳动关系；（二）参加采购活动前3年内担任供应商的董事、监事；（三）参加采购活动前3年内是供应商的控股股东或者实际控制人；（四）与供应商的法定代表人或者负责人有夫妻、直系血亲、三代以内旁系血亲或者近姻亲关系；（五）与供应商有其他可能影响政府采购活动公平、公正进行的关系。供应商认为采购人员及相关人员与其他供应商有利害关系的，可以向采购人或者采购代理机构书面提出回避申请，并说明理由。采购人或者采购代理机构应当及时询问被申请回避人员，有利害关系的被申请回避人员应当回避。"⟩
    methods := [.literal, .systematic]
    conclusion := "五类利害关系与书面回避申请"
    scopeNote := "各规则共用同一记录和时间轴。对照结果取决于列明的解释及外部事实。"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 75, "条文"⟩,
      "政府采购评审专家未按照采购文件规定的评审程序、评审方法和评审标准进行独立评审或者泄露评审文件、评审情况的，由财政部门给予警告，并处2000元以上2万元以下的罚款；影响中标、成交结果的，处2万元以上5万元以下的罚款，禁止其参加政府采购评审活动。政府采购评审专家与供应商存在利害关系未回避的，处2万元以上5万元以下的罚款，禁止其参加政府采购评审活动。政府采购评审专家收受采购人、采购代理机构、供应商贿赂或者获取其他不正当利益，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，处2万元以上5万元以下的罚款，禁止其参加政府采购评审活动。政府采购评审专家有上述违法行为的，其评审意见无效，不得获取评审费；有违法所得的，没收违法所得；给他人造成损失的，依法承担民事责任。"⟩, .relatedProvision, "评审偏离泄密回避利益分流"⟩,
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 67, "条文"⟩,
      "评标委员会或者其成员存在下列情形导致评标结果无效的，采购人、采购代理机构可以重新组建评标委员会进行评标，并书面报告本级财政部门，但采购合同已经履行的除外：（一）评标委员会组成不符合本办法规定的；（二）有本办法第六十二条第一至五项情形的；（三）评标委员会及其成员独立评标受到非法干预的；（四）有政府采购法实施条例第七十五条规定的违法行为的。有违法违规行为的原评标委员会成员不得参加重新组建的评标委员会。"⟩, .companionNorm, "重组许可和人员禁入及冲突筛查"⟩] }
  (
    @RuleGauge.Cross.conflicted,
    @RuleGauge.Cross.nonRecusal)

end RuleGauge.Sources.Cross.Persons
