-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Policy.Domestic

/-!
Energy-saving and environmental-label products.
财库〔2019〕9号 (in force 2019-04-01): category lists plus valid certificates
decide priority or mandatory purchase. 财库〔2019〕19号 (energy list, ★ marks
mandatory items) and 财库〔2019〕18号 (environmental-label list, no ★).
No national text fixes the size or form of the "priority treatment" (9号第五条);
the solicitation must. Stacking with other price preferences is not addressed.
-/
namespace RuleGauge.Policy

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Catalogue where | energy | environment
  deriving DecidableEq, Repr

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Listing where | unlisted | priority | mandatory
  deriving DecidableEq, Repr

/-- 9号第一条 (category lists); 19号附件注3 (★ = 政府强制采购);
    18号附件 has no ★, so every listed environmental item is priority only. -/
@[legal_model] def listing (c : Catalogue) (listed star : Bool) : Listing :=
  if !listed then .unlisted
  else match c with
    | .energy => if star then .mandatory else .priority
    | .environment => .priority

theorem environment_never_mandatory (listed star : Bool) :
    listing .environment listed star ≠ .mandatory := by
  cases listed <;> simp [listing]

/-- `certificate`: 9号第二条 — issued by a state-designated certifier and in
    force; 19号附件注1 — under the current national standard at grade 2. -/
@[legal_model] structure GreenItem where
  listing : Listing
  certificate : Bool
  deriving DecidableEq, Repr

/-- 9号第二条, mandatory purchase: an uncertified product in a ★ category
    cannot be procured. -/
@[legal_model] def admissible (i : GreenItem) : Bool := i.listing != .mandatory || i.certificate

/-- 9号第二条、第五条: listed and certified products receive the preference. -/
@[legal_model] def preferenceDue (i : GreenItem) : Bool := i.listing != .unlisted && i.certificate

/-- Form fixed by the solicitation; the national texts give no range. -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive GreenForm where | nothing | points (n : Nat) | deduction (bp : Nat)
  deriving DecidableEq, Repr

@[legal_model] def greenGrant (doc : GreenForm) (i : GreenItem) : GreenForm :=
  if preferenceDue i then doc else .nothing

theorem uncertified_mandatory (i : GreenItem) (h : i.listing = .mandatory) :
    admissible i = i.certificate := by
  simp [admissible, h]

/-- In a mandatory category every admissible item receives the same treatment,
    so a "priority" clause there cannot change any ranking. -/
theorem mandatory_preference_uniform (doc : GreenForm) (i j : GreenItem)
    (hi : i.listing = .mandatory) (hj : j.listing = .mandatory)
    (ai : admissible i = true) (aj : admissible j = true) :
    greenGrant doc i = greenGrant doc j := by
  simp_all [admissible, greenGrant, preferenceDue]

theorem unlisted_nothing (doc : GreenForm) (i : GreenItem) (h : i.listing = .unlisted) :
    greenGrant doc i = .nothing := by
  simp [greenGrant, preferenceDue, h]

end RuleGauge.Policy

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Policy.Green

@[legal_model] def ruleCK1909001 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck1909" "财政部发展改革委生态环境部市场监管总局关于调整优化节能产品、环境标志产品政府采购执行机制的通知", "2019-04-01", 1, "第一部分"⟩,
      "一、对政府采购节能产品、环境标志产品实施品目清单管理。财政部、发展改革委、生态环境部等部门根据产品节能环保性能、技术水平和市场成熟程度等因素，确定实施政府优先采购和强制采购的产品类别及所依据的相关标准规范，以品目清单的形式发布并适时调整。不再发布“节能产品政府采购清单”和“环境标志产品政府采购清单”。"⟩
    methods := [.literal, .systematic]
    conclusion := "品目清单管理优先与强制采购类别"
    scopeNote := "仅剩判断：品目类别及所依据标准由发布部门根据产品节能环保性能、技术水平和市场成熟程度确定（裁量）；品目逐项见CK1919-002、CK1918-002"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck1918" "环境标志产品政府采购品目清单", "2019-04-01", 1, "附件注"⟩,
      "环境标志产品认证应依据相关标准的最新版本"⟩, .companionNorm, "环境标志清单无强制品目均为优先采购"⟩,
      ⟨⟨⟨.pending "procurement-ck1919" "节能产品政府采购品目清单", "2019-04-01", 1, "附件注"⟩,
      "1.节能产品认证应依据相关国家标准的最新版本，依据国家标准中二级能效（水效）指标。2.上述产品中认证标准发生变更的，依据原认证标准获得的、仍在有效期内的认证证书可使用至2019年6月1日。3.以“★”标注的为政府强制采购产品。"⟩, .companionNorm, "星号品目为强制采购其余优先，依二级能效认证"⟩] }
  @RuleGauge.Policy.listing

@[legal_model] def ruleCK1909002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck1909" "财政部发展改革委生态环境部市场监管总局关于调整优化节能产品、环境标志产品政府采购执行机制的通知", "2019-04-01", 2, "第二部分"⟩,
      "二、依据品目清单和认证证书实施政府优先采购和强制采购。采购人拟采购的产品属于品目清单范围的，采购人及其委托的采购代理机构应当依据国家确定的认证机构出具的、处于有效期之内的节能产品、环境标志产品认证证书，对获得证书的产品实施政府优先采购或强制采购。"⟩
    methods := [.literal, .systematic]
    conclusion := "依清单和有效认证证书实施优先或强制采购"
    scopeNote := "仅剩判断：认证证书是否真实、出证机构是否为国家确定的认证机构" }
  (
    @RuleGauge.Policy.admissible,
    @RuleGauge.Policy.preferenceDue)

@[legal_model] def ruleCK1909005 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck1909" "财政部发展改革委生态环境部市场监管总局关于调整优化节能产品、环境标志产品政府采购执行机制的通知", "2019-04-01", 5, "第五部分"⟩,
      "五、加大政府绿色采购力度。对于已列入品目清单的产品类别，采购人可在采购需求中提出更高的节约资源和保护环境要求，对符合条件的获证产品给予优先待遇。对于未列入品目清单的产品类别，鼓励采购人综合考虑节能、节水、环保、循环、低碳、再生、有机等因素，参考相关国家标准、行业标准或团体标准，在采购需求中提出相关绿色采购要求，促进绿色产品推广应用。"⟩
    methods := [.literal, .systematic]
    conclusion := "清单内获证产品给予优先待遇及非清单绿色要求"
    scopeNote := "仅剩判断：优先待遇的幅度与形式（全国文件未规定，由采购文件定）、更高节约资源和保护环境要求及非清单品目绿色要求的设定；与其他价格扣除叠加全国文件未规定" }
  @RuleGauge.Policy.greenGrant

end RuleGauge.Sources.Policy.Green
