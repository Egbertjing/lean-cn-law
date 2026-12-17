-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Selection
import CnLaw.Semantics.Economic.GovernmentProcurement.LowPrice
import CnLaw.Semantics.Economic.GovernmentProcurement.Domain

/-!
An ordinary public tender only. Input validation is separate from the
legal stage reached. NoOpen, noEvaluate and shortPool name different stops.
Only a completed review permits computing the scoring benchmark.
-/
namespace RuleGauge
namespace Audit

@[legal_model] structure File where
  config : Config
  rules : Standards
  bids : List Submission
  decisions : List Nat := []
  deriving Repr

@[legal_auxiliary "程序的中间状态或计算结果标签，实际条件见返回该类型的判断函数。"]
inductive Stage where
  | noOpen | noEvaluate | shortPool | review | shortValid
  | brandPending | invalidDecision | ranked | invalidInput
  deriving Repr, DecidableEq, BEq

@[legal_model] def Stage.label : Stage → String
  | .noOpen => "noOpen"
  | .noEvaluate => "noEvaluate"
  | .shortPool => "shortPool"
  | .review => "review"
  | .shortValid => "shortValid"
  | .brandPending => "brandPending"
  | .invalidDecision => "invalidDecision"
  | .ranked => "ranked"
  | .invalidInput => "invalidInput"

@[legal_model] def File.wellFormed (a : File) : Bool :=
  let c := a.config
  let ids := a.bids.map (·.bid.id)
  a.rules.legalWindow && c.unit > 0 && c.weight ≤ 100 && floorWeight c ≤ c.weight &&
  10 ≤ c.discount && c.discount ≤ 20 && ids.eraseDups.length == ids.length &&
  a.bids.all (fun x => x.bid.id > 0 && x.bid.price > 0 && (!c.goods || x.bid.brand > 0) &&
    x.bid.quality ≤ (100 - c.weight)*c.unit && x.review ≤ 2)

@[legal_model] def File.qualifiedPool (a : File) := a.bids.filter (·.qualified)

@[legal_model] def File.reference (a : File) : List Submission :=
  a.qualifiedPool.filter (fun x => x.conforming && decide (x.bid.price ≤ a.rules.ceiling))

@[legal_model] def File.prices (a : File) : List Nat := a.reference.map (·.bid.price)

@[legal_model] def File.summary (a : File) := facts a.rules a.prices

@[legal_model] def File.byVerdict (a : File) (v : Verdict) : List Submission :=
  let u := a.summary
  a.reference.filter (fun x => decide (classify a.rules u x = v))

@[legal_model] def File.admitted (a : File) := (a.byVerdict .cleared).map Submission.bid

@[legal_model] def File.idsFor (a : File) (v : Verdict) := (a.byVerdict v).map (·.bid.id)

@[legal_model] structure Result where
  stage : Stage
  reference : List Nat := []
  flags : List (Nat × Nat) := []
  pending : List Nat := []
  rejected : List Nat := []
  valid : List Nat := []
  base : Nat := 0
  selected : List Nat := []
  ranks : List Rank := []
  ties : Bool × Bool := (false,false)
  deriving Repr, DecidableEq, BEq

@[legal_model] def traceOf (a : File) (s : Stage) : Result :=
  let u := a.summary
  { stage := s
    reference := a.reference.map (·.bid.id)
    flags := a.reference.map (fun x => (x.bid.id,(flags a.rules u x).code))
    pending := a.idsFor .pending
    rejected := a.idsFor .excluded
    valid := a.admitted.map Bid.id }

/-- Do not use submitted decisions to recalculate the price minimum. -/
@[legal_model] def finish (a : File) : Result :=
  let xs := a.admitted
  let b := base a.config.discount xs
  match selectCandidates a.config xs a.decisions with
  | .pending => { traceOf a .brandPending with base := b }
  | .invalid => { traceOf a .invalidDecision with base := b }
  | .ranked ys rs t u =>
    { traceOf a .ranked with base := b, selected := ys.map Bid.id, ranks := rs, ties := (t,u) }

@[legal_model] def afterReview (a : File) : Result :=
  if a.idsFor .pending ≠ [] then traceOf a .review
  else if groupCount a.config a.admitted < 3 then traceOf a .shortValid
  else match check a.config a.admitted with
    | .error _ => { stage := .invalidInput }
    | .ok _ => finish a

@[legal_model] def assess (a : File) : Result :=
  if !a.wellFormed then { stage := .invalidInput }
  else if a.bids.length < 3 then { stage := .noOpen }
  else if a.qualifiedPool.length < 3 then { stage := .noEvaluate }
  else if groupCount a.config (a.reference.map Submission.bid) < 3 then { stage := .shortPool }
  else afterReview a

@[legal_model] def Ready (a : File) : Prop :=
  a.wellFormed = true ∧ 3 ≤ a.bids.length ∧ 3 ≤ a.qualifiedPool.length ∧
  3 ≤ groupCount a.config (a.reference.map Submission.bid)

theorem reference_iff (a : File) (x : Submission) :
    x ∈ a.reference ↔ x ∈ a.bids ∧ x.qualified = true ∧
      x.conforming = true ∧ x.bid.price ≤ a.rules.ceiling := by
  simp [File.reference,File.qualifiedPool,and_left_comm,and_comm]

theorem byVerdict_iff (a : File) (x : Submission) (v : Verdict) :
    x ∈ a.byVerdict v ↔ x ∈ a.reference ∧ classify a.rules a.summary x = v := by
  simp [File.byVerdict]

theorem admitted_iff (a : File) (b : Bid) :
    b ∈ a.admitted ↔ ∃ x ∈ a.reference,
      ((flags a.rules a.summary x).code = 0 ∨ x.review = 1) ∧ x.bid = b := by
  simp [File.admitted, byVerdict_iff,cleared_iff,and_assoc]

theorem verdict_disjoint (a : File) (x : Submission) {v w : Verdict} (h : v ≠ w)
    (hx : x ∈ a.byVerdict v) : x ∉ a.byVerdict w := by
  intro hw
  exact h (((byVerdict_iff ..).mp hx).2.symm.trans ((byVerdict_iff ..).mp hw).2)

theorem verdict_complete (a : File) (x : Submission) (hx : x ∈ a.reference) :
    x ∈ a.byVerdict .pending ∨ x ∈ a.byVerdict .excluded ∨ x ∈ a.byVerdict .cleared := by
  simp only [byVerdict_iff,hx,true_and]
  cases classify a.rules a.summary x <;> simp

theorem no_open (a : File) (ok : a.wellFormed = true) (few : a.bids.length < 3) :
    (assess a).stage = .noOpen := by simp [assess,ok,few]

theorem no_evaluate (a : File) (ok : a.wellFormed = true)
    (many : 3 ≤ a.bids.length) (few : a.qualifiedPool.length < 3) :
    (assess a).stage = .noEvaluate := by simp [assess,ok,Nat.not_lt.mpr many,few]

theorem ready_assess (a : File) (ready : Ready a) :
    assess a = afterReview a := by
  obtain ⟨ok,num,qual,groups⟩ := ready
  simp [assess,ok,Nat.not_lt.mpr num,Nat.not_lt.mpr qual,Nat.not_lt.mpr groups]

theorem pending_blocks (a : File) (ready : Ready a) (h : a.idsFor .pending ≠ []) :
    (assess a).stage = .review ∧ (assess a).base = 0 ∧
    (assess a).selected = [] ∧ (assess a).ranks = [] := by
  rw [ready_assess a ready]
  simp [afterReview,h,traceOf]

theorem fewer_valid (a : File) (ready : Ready a)
    (no : a.idsFor .pending = []) (few : groupCount a.config a.admitted < 3) :
    assess a = traceOf a .shortValid := by simp [ready_assess a ready,afterReview,no,few]

theorem ranked_gate (a : File) (h : (assess a).stage = .ranked) :
    Ready a ∧ a.idsFor .pending = [] ∧ 3 ≤ groupCount a.config a.admitted ∧
      check a.config a.admitted = .ok () ∧ assess a = finish a := by
  unfold assess at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i ok num qual grp
  have ready : Ready a :=
    ⟨by simpa using ok,Nat.le_of_not_gt num,Nat.le_of_not_gt qual,Nat.le_of_not_gt grp⟩
  unfold afterReview at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i no many _ val hval
  cases val
  have n : a.idsFor .pending = [] := by simpa using no
  exact ⟨ready,n,Nat.le_of_not_gt many,hval, by
    simp [ready_assess a ready,afterReview,n,many,hval]⟩

theorem finish_base (a : File) :
    (finish a).base = base a.config.discount a.admitted := by
  unfold finish
  dsimp only
  split <;> rfl

theorem ranked_base (a : File) (h : (assess a).stage = .ranked) :
    (assess a).base = base a.config.discount a.admitted :=
  (congrArg Result.base (ranked_gate a h).2.2.2.2).trans (finish_base a)

theorem ranked_bounded (a : File) (h : (assess a).stage = .ranked)
    (x : Bid) (hx : x ∈ a.admitted) :
    0 < (assess a).base ∧ 0 < (row a.config a.admitted x).den ∧
      (row a.config a.admitted x).num ≤ 100 * (row a.config a.admitted x).den := by
  rw [ranked_base a h]
  exact checked_row a.config a.admitted (ranked_gate a h).2.2.2.1 x hx

theorem blocked_has_no_ranks (a : File) (h : (assess a).stage ≠ .ranked) :
    (assess a).ranks = [] ∧ (assess a).selected = [] := by
  have safe : ∀ t : Result, t = assess a → t.stage ≠ .ranked → t.ranks = [] ∧ t.selected = [] := by
    intro t defn
    subst t
    unfold assess afterReview finish
    dsimp only
    repeat' first | (split <;> try exact fun _ => ⟨rfl,rfl⟩) | done
    all_goals simp [traceOf]
  exact safe _ rfl h

theorem ranked_selection (a : File) (h : (assess a).stage = .ranked) :
    ∃ ys rs o t, selectCandidates a.config a.admitted a.decisions = .ranked ys rs o t ∧
    (assess a).selected = ys.map Bid.id ∧ (assess a).ranks = rs ∧ (assess a).ties = (o,t) := by
  have e0 := (ranked_gate a h).2.2.2.2
  rw [e0] at h ⊢
  unfold finish at h ⊢
  dsimp only at h ⊢
  cases e : selectCandidates a.config a.admitted a.decisions with
  | pending => rw [e] at h; cases h
  | invalid => rw [e] at h; cases h
  | ranked ys rs o t => exact ⟨ys,rs,o,t,rfl,rfl,rfl,rfl⟩

theorem representatives (a : File) (h : (assess a).stage = .ranked) :
    ∃ ys, (assess a).selected = ys.map Bid.id ∧
      (assess a).ranks = rankAt a.config (assess a).base ys ∧
      (∀ x ∈ a.admitted, ∃ y ∈ ys, sameGroup a.config.goods x y = true ∧
        ∀ z ∈ ys, sameGroup a.config.goods x z = true → z = y) := by
  obtain ⟨ys,rs,o,t,ok,chosen,ranked,_⟩ := ranked_selection a h
  exact ⟨ys,chosen,by rw [ranked,ranked_base a h]; exact (ranked_spec ok).2.2.1,
    fun x hx => ranked_unique ok x hx⟩

theorem selected_evidence (a : File) (h : (assess a).stage = .ranked)
    (i : Nat) (hi : i ∈ (assess a).selected) :
    ∃ x ∈ a.reference, x.bid.id = i ∧
      ((flags a.rules a.summary x).code = 0 ∨ x.review = 1) ∧
      RuleGauge.qualified a.config.w a.config.discount a.config.goods a.admitted x.bid = true := by
  obtain ⟨ys,rs,o,t,ok,chosen,_⟩ := ranked_selection a h
  rw [chosen] at hi
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp hi
  obtain ⟨mem,q,_⟩ := (ranked_member_iff ok b).mp hb
  obtain ⟨x,hx,reason,rfl⟩ := (admitted_iff a b).mp mem
  exact ⟨x,hx,eq,reason,q⟩

theorem reference_perm (a b : File) (same : a.rules = b.rules)
    (order : a.bids.Perm b.bids) : a.reference.Perm b.reference := by
  unfold File.reference File.qualifiedPool
  rw [same]
  exact (order.filter _).filter _

theorem admitted_perm (a b : File) (same : a.rules = b.rules)
    (order : a.bids.Perm b.bids) : a.admitted.Perm b.admitted := by
  have p := reference_perm a b same order
  have u : a.summary = b.summary := by
    unfold File.summary File.prices
    rw [same]
    exact facts_perm b.rules (p.map _)
  unfold File.admitted File.byVerdict
  rw [same,u]
  exact (p.filter _).map _

/-- Altering a single policy rate does not enter the low-price screen. -/
theorem discount_separate (a : File) (d : Nat) :
    let b := { a with config := {a.config with discount := d} }
    a.prices = b.prices ∧ a.summary = b.summary ∧
      a.admitted = b.admitted ∧ a.idsFor .pending = b.idsFor .pending ∧
      a.idsFor .excluded = b.idsFor .excluded := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Audit
end RuleGauge

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Pipeline

@[legal_model] def ruleCK26002005 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 2, "二(一)序句"⟩,
      "（一）采购人应当在采购文件中明确，政府采购评审中出现下列情形之一的，评审委员会应当启动异常低价投标（响应）审查程序："⟩
    methods := [.literal, .systematic]
    conclusion := "四项任一命中即启动审查；待审时不出基准价和排名；采购文件须载明启动比例，评审时所用比例须与文件一致"
    scopeNote := "仅剩判断：报价按政策扣除前还是扣除后比较（原文只写“投标（响应）报价”，两种读法结论不同且两个方向都有——扣除前不触发而扣除后触发、扣除前触发而扣除后不触发（price_basis_diverges、price_basis_both_ways），哪种口径触发更少无一般结论，待律师判断）；采购文件未载明启动条件时评审委员会是否仍按默认比例审查原文未写，返回 none"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 2, "二(二)第2段"⟩,
      "评审委员会依据专业经验，参考同类项目中标（成交）价格、类似产品市场价格水平、行业人工费用标准、国家有关部门指导行业协会发布的行业平均成本等情况，对报价合理性进行判断。投标（响应）供应商不能提供书面说明、证明材料，或者提供的书面说明、证明材料不能证明其报价合理性的，评审委员会应当将其作为无效投标（响应）处理。"⟩, .relatedProvision, "不能提供说明或不能证明合理的作无效投标，剔出有效名单后再算基准价；恰好两种情形作无效：不能提供说明材料，或提供了但不能证明合理；说明期限未到不得作无效"⟩,
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 60, "条文"⟩,
      "评标委员会认为投标人的报价明显低于其他通过符合性审查投标人的报价，有可能影响产品质量或者不能诚信履约的，应当要求其在评标现场合理的时间内提供书面说明，必要时提交相关证明材料；投标人不能证明其报价合理性的，评标委员会应当将其作为无效投标处理。"⟩, .companionNorm, "委员会认为明显低价时先要求说明，不能证明合理才作无效投标；与财库〔2026〕2号第4项一并作外部专业判断输入"⟩,
      ⟨⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 2, "二(二)第1段"⟩,
      "（二）评审委员会启动异常低价投标（响应）审查后，属于前述第1项至第4项情形的，应当要求相关供应商在评审现场合理的时间内对投标（响应）价格作出解释，提供项目具体成本测算等与报价合理性相关的书面说明及必要的证明材料，包括但不限于原材料成本、人工成本、制造费用等，给予相关供应商的合理时间一般不少于30分钟。其中，属于第3项情形，供应商已随投标（响应）文件一并提交相关书面说明及必要的证明材料的，在评审现场可不再重复提交。"⟩, .relatedProvision, "触发后先给说明机会；未审结不认定无效、不出排名；每个触发者都须被要求说明；30分钟及以上必合规，少于30分钟须有例外认定；免重复提交只适用第3项"⟩,
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 55, "条文"⟩,
      "综合评分法，是指投标文件满足招标文件全部实质性要求，且按照评审因素的量化指标评审得分最高的投标人为中标候选人的评标方法。评审因素的设定应当与投标人所提供货物服务的质量相关，包括投标报价、技术或者服务水平、履约能力、售后服务等。资格条件不得作为评审因素。评审因素应当在招标文件中规定。评审因素应当细化和量化，且与相应的商务条件和采购需求对应。商务条件和采购需求指标有区间规定的，评审因素应当量化到相应区间，并设置各区间对应的不同分值。评标时，评标委员会各成员应当独立对每个投标人的投标文件进行评价，并汇总每个投标人的得分。货物项目的价格分值占总分值的比重不得低于30%；服务项目的价格分值占总分值的比重不得低于10%。执行国家统一定价标准和采用固定价格采购的项目，其价格不列为评审因素。价格分应当采用低价优先法计算，即满足招标文件要求且投标价格最低的投标报价为评标基准价，其价格分为满分。其他投标人的价格分统一按照下列公式计算：投标报价得分=(评标基准价／投标报价)×100评标总得分＝F1×A1＋F2×A2＋……＋Fn×AnF1、F2……Fn分别为各项评审因素的得分；A1、A2、……An分别为各项评审因素所占的权重(A1＋A2＋……＋An＝1)。评标过程中，不得去掉报价中的最高报价和最低报价。因落实政府采购政策进行价格调整的，以调整后的价格计算评标基准价和投标报价。"⟩, .companionNorm, "价格分=基准价/报价×价格权重，基准价取审查后有效投标中调整后最低价，用政策调整后价格；货物权重不低于30服务不低于10；固定价不计价格分"⟩] }
  (
    @RuleGauge.Audit.Stage.label,
    @RuleGauge.Audit.File.qualifiedPool,
    @RuleGauge.Audit.File.prices,
    @RuleGauge.Audit.File.idsFor,
    @RuleGauge.Audit.traceOf,
    @RuleGauge.Audit.finish,
    @RuleGauge.Audit.afterReview,
    @RuleGauge.Audit.assess,
    @RuleGauge.Audit.Ready)

@[legal_model] def ruleCK26002010 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 2, "二(一)比例上调段"⟩,
      "采购人可以结合具体项目实际情况，提高上述第1项至第3项中启动异常低价投标（响应）审查的数值标准，但是最高不得超过65%。"⟩
    methods := [.literal, .systematic]
    conclusion := "前三项比例只能上调且最高65%；上调只会增加触发；前三项比例各自只能从50/50/45上调且不超过65；合法比例触发的至少包括默认比例触发的；评审时改比例被判出"
    scopeNote := "仅剩判断：是否“结合具体项目实际情况”提高数值标准及提高多少" }
  @RuleGauge.Audit.File.wellFormed

@[legal_model] def ruleCK26002006 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 2, "二(一)1"⟩,
      "1.投标（响应）报价低于全部通过符合性审查供应商投标（响应）报价平均值50%的，即投标（响应）报价<全部通过符合性审查供应商投标（响应）报价平均值×50%；"⟩
    methods := [.literal, .systematic]
    conclusion := "全部通过符合性审查者原报价均值×比例，严格小于，含被查者本人，同品牌逐家计入；均值含被查者本人，比只与其他人均值比更难触发"
    scopeNote := "仅剩判断：各供应商是否通过符合性审查（上游评审结论）、同品牌是否按87号令第31条按一家计算（原文未明，待律师判断）；报价扣除前后口径同序句" }
  @RuleGauge.Audit.File.reference

@[legal_model] def ruleCK26002013 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 2, "二(二)第2段"⟩,
      "评审委员会依据专业经验，参考同类项目中标（成交）价格、类似产品市场价格水平、行业人工费用标准、国家有关部门指导行业协会发布的行业平均成本等情况，对报价合理性进行判断。投标（响应）供应商不能提供书面说明、证明材料，或者提供的书面说明、证明材料不能证明其报价合理性的，评审委员会应当将其作为无效投标（响应）处理。"⟩
    methods := [.literal, .systematic]
    conclusion := "不能提供说明或不能证明合理的作无效投标，剔出有效名单后再算基准价；恰好两种情形作无效：不能提供说明材料，或提供了但不能证明合理；说明期限未到不得作无效"
    scopeNote := "仅剩判断：书面说明和证明材料能否证明报价合理（参考同类中标价、市场价、人工费用标准、行业平均成本）；剔除后是否用剩余名单再判触发原文未写，模型不循环重算" }
  (
    @RuleGauge.Audit.File.summary,
    @RuleGauge.Audit.File.byVerdict,
    @RuleGauge.Audit.File.admitted)

end RuleGauge.Sources.Pipeline
