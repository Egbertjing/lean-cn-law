-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Evaluation

/-!
Review under 财库〔2026〕2号 in the ordinary, pre-specified numerical window.
Use original prices before any policy deduction. The reference pool does
not shrink while applications are being reviewed. A flag requests a review.
-/
namespace RuleGauge
namespace Audit

@[legal_model] structure Standards where
  budget : Nat
  limit : Nat
  meanPct : Nat := 50
  secondPct : Nat := 50
  capPct : Nat := 45
  distinct : Bool := false
  deriving DecidableEq, Repr

@[legal_model] def Standards.ceiling (r : Standards) : Nat :=
  if r.limit = 0 then r.budget else r.limit

@[legal_model] def Standards.legalWindow (r : Standards) : Bool :=
  r.budget > 0 && r.limit ≤ r.budget &&
  50 ≤ r.meanPct && r.meanPct ≤ 65 &&
  50 ≤ r.secondPct && r.secondPct ≤ 65 &&
  45 ≤ r.capPct && r.capPct ≤ 65

/-- These fields are external determinations. A decision is read only if
review is actually triggered. -/
@[legal_model] structure Submission where
  bid : Bid
  qualified : Bool := true
  conforming : Bool := true
  expert : Bool := false
  review : Nat := 0
  deriving DecidableEq, Repr, Inhabited

@[legal_model] def minimum (ps : List Nat) := ps.min?.getD 0

theorem minimum_spec {ps : List Nat} (hn : ps ≠ []) :
    minimum ps ∈ ps ∧ ∀ p ∈ ps, minimum ps ≤ p := by
  unfold minimum
  cases h : ps.min? with
  | none => exact False.elim (hn (List.min?_eq_none_iff.mp h))
  | some a =>
    exact List.min?_eq_some_iff.mp h

theorem minimum_perm {ps qs : List Nat} (h : ps.Perm qs) :
    minimum ps = minimum qs := by
  by_cases e : ps = []
  · subst ps
    rw [List.eq_nil_of_length_eq_zero h.length_eq.symm]
  have f : qs ≠ [] := by
    intro n
    subst qs
    exact e (List.eq_nil_of_length_eq_zero h.length_eq)
  obtain ⟨hp,lp⟩ := minimum_spec e
  obtain ⟨hq,lq⟩ := minimum_spec f
  exact Nat.le_antisymm (lp _ (h.mem_iff.mpr hq)) (lq _ (h.mem_iff.mp hp))

@[legal_model] def higher (ps : List Nat) := ps.filter (fun p => decide (minimum ps < p))

/-- Default counts suppliers at tied prices separately. In the distinct-price
sensitivity analysis, absence of a higher price yields 0 and no second flag. -/
@[legal_model] def second (distinct : Bool) (ps : List Nat) : Nat :=
  if !distinct && ps.count (minimum ps) ≥ 2 then minimum ps else minimum (higher ps)

theorem second_perm (distinct : Bool) {ps qs : List Nat} (h : ps.Perm qs) :
    second distinct ps = second distinct qs := by
  unfold second higher
  rw [minimum_perm h,h.count_eq,minimum_perm (h.filter (fun p => decide (minimum qs < p)))]

theorem second_tied {ps : List Nat} (h : 2 ≤ ps.count (minimum ps)) :
    second false ps = minimum ps := by
  simp [second,h]

theorem second_unique {ps : List Nat} (h : ps.count (minimum ps) ≤ 1) :
    second false ps = second true ps := by
  have t : ¬ 2 ≤ ps.count (minimum ps) := by omega
  simp [second,t]

theorem distinct_spec {ps : List Nat} (hn : higher ps ≠ []) :
    second true ps ∈ ps ∧ minimum ps < second true ps ∧
      ∀ p ∈ ps, minimum ps < p → second true ps ≤ p := by
  have e : second true ps = minimum (higher ps) := by simp [second]
  rw [e]
  obtain ⟨hm,hl⟩ := minimum_spec hn
  rw [higher,List.mem_filter] at hm
  exact ⟨hm.1,of_decide_eq_true hm.2,
    fun p hp gt => hl p (List.mem_filter.mpr ⟨hp,decide_eq_true gt⟩)⟩

@[legal_auxiliary "列表、计数或整数比较的推导，命题本身不作个案判断。"]
theorem total_perm {ps qs : List Nat} (h : ps.Perm qs) : ps.sum = qs.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

@[legal_model] structure Facts where
  n : Nat
  total : Nat
  secondPrice : Nat
  deriving DecidableEq, Repr

@[legal_model] def facts (r : Standards) (ps : List Nat) : Facts :=
  ⟨ps.length,ps.sum,second r.distinct ps⟩

theorem facts_perm (r : Standards) {ps qs : List Nat} (h : ps.Perm qs) :
    facts r ps = facts r qs := by
  simp only [facts,h.length_eq,total_perm h,second_perm _ h]

@[legal_model] structure Flags where
  mean : Bool
  next : Bool
  ceiling : Bool
  expert : Bool
  deriving DecidableEq, Repr

@[legal_model] def Flags.code (f : Flags) : Nat :=
  f.mean.toNat + 2 * f.next.toNat + 4 * f.ceiling.toNat + 8 * f.expert.toNat

theorem flag_encoding (f : Flags) :
    f.code ≠ 0 ↔ f.mean = true ∨ f.next = true ∨ f.ceiling = true ∨ f.expert = true := by
  rcases f with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

@[legal_model] def flags (r : Standards) (u : Facts) (x : Submission) : Flags :=
  let p := x.bid.price
  ⟨decide (100 * p * u.n < r.meanPct * u.total),
   decide (100 * p < r.secondPct * u.secondPrice),
   decide (100 * p < r.capPct * r.ceiling), x.expert⟩

theorem trigger_iff (r : Standards) (ps : List Nat) (x : Submission) :
    (flags r (facts r ps) x).code ≠ 0 ↔
      100 * x.bid.price * ps.length < r.meanPct * ps.sum ∨
      100 * x.bid.price < r.secondPct * second r.distinct ps ∨
      100 * x.bid.price < r.capPct * r.ceiling ∨ x.expert = true := by
  rw [flag_encoding]
  simp [flags,facts] <;> grind

theorem no_numeric_trigger_at_equality (r : Standards) (u : Facts) (x : Submission)
    (a : 100 * x.bid.price * u.n = r.meanPct * u.total)
    (b : 100 * x.bid.price = r.secondPct * u.secondPrice)
    (c : 100 * x.bid.price = r.capPct * r.ceiling) :
    (flags r u x).code ≠ 0 ↔ x.expert = true := by
  rw [flag_encoding]
  simp only [flags,decide_eq_true_eq]
  have ma : ¬100 * x.bid.price * u.n < r.meanPct * u.total := by omega
  have ne : ¬100 * x.bid.price < r.secondPct * u.secondPrice := by omega
  have cl : ¬100 * x.bid.price < r.capPct * r.ceiling := by omega
  simp [ma,ne,cl]

theorem flag_depends_only_on_price_and_expert (r : Standards) (u : Facts)
    (x y : Submission) (price : x.bid.price = y.bid.price) (e : x.expert = y.expert) :
    flags r u x = flags r u y := by
  simp [flags,price,e]

theorem trigger_monotone (r s : Standards) (u : Facts) (x : Submission)
    (ma : r.meanPct ≤ s.meanPct) (se : r.secondPct ≤ s.secondPct)
    (ca : r.capPct ≤ s.capPct) (ce : r.ceiling = s.ceiling)
    (t : (flags r u x).code ≠ 0) : (flags s u x).code ≠ 0 := by
  simp only [flag_encoding,flags,decide_eq_true_eq,ce] at t ⊢
  have a := Nat.mul_le_mul_right u.total ma
  have b := Nat.mul_le_mul_right u.secondPrice se
  have c := Nat.mul_le_mul_right s.ceiling ca
  rcases t with t|t|t|t
  · exact .inl (Nat.lt_of_lt_of_le t a)
  · exact .inr (.inl (Nat.lt_of_lt_of_le t b))
  · exact .inr (.inr (.inl (Nat.lt_of_lt_of_le t c)))
  · exact .inr (.inr (.inr t))

/-- An entrant's original quote z determines the new mean test exactly. -/
theorem mean_entry_iff (r : Standards) (x : Submission) (ps : List Nat) (z : Nat) :
    (flags r (facts r (z::ps)) x).mean = true ↔
    100 * x.bid.price * ps.length + 100 * x.bid.price <
      r.meanPct * z + r.meanPct * ps.sum := by
  simp [flags,facts,Nat.mul_add]

theorem mean_entry_monotone (r : Standards) (x : Submission) (ps : List Nat) (a b : Nat)
    (h : a ≤ b) (trig : (flags r (facts r (a::ps)) x).mean = true) :
    (flags r (facts r (b::ps)) x).mean = true := by
  rw [mean_entry_iff] at trig ⊢
  have t := Nat.mul_le_mul_left r.meanPct h
  omega

theorem tied_min_cannot_trigger_second (r : Standards) (ps : List Nat) (x : Submission)
    (mode : r.distinct = false) (pct : r.secondPct ≤ 100) (mem : x.bid.price ∈ ps)
    (repeated : 2 ≤ ps.count (minimum ps)) :
    (flags r (facts r ps) x).next = false := by
  have h := (minimum_spec (List.ne_nil_of_mem mem)).2 _ mem
  have hh := Nat.mul_le_mul pct h
  simp [flags, facts,mode,second_tied repeated, Nat.not_lt.mpr hh]

@[legal_auxiliary "程序的中间状态或计算结果标签，实际条件见返回该类型的判断函数。"]
inductive Verdict where
  | cleared | pending | excluded
  deriving DecidableEq, Repr

@[legal_model] def classify (r : Standards) (u : Facts) (x : Submission) : Verdict :=
  if (flags r u x).code = 0 then .cleared
  else if x.review = 1 then .cleared
  else if x.review = 2 then .excluded
  else .pending

theorem cleared_iff (r : Standards) (u : Facts) (x : Submission) :
    classify r u x = .cleared ↔ (flags r u x).code = 0 ∨ x.review = 1 := by
  unfold classify
  split <;> simp_all
  split <;> simp_all

theorem excluded_iff (r : Standards) (u : Facts) (x : Submission) :
    classify r u x = .excluded ↔ (flags r u x).code ≠ 0 ∧ x.review = 2 := by
  unfold classify
  split <;> simp_all
  split <;> simp_all <;> omega

theorem pending_iff (r : Standards) (u : Facts) (x : Submission) :
    classify r u x = .pending ↔
      (flags r u x).code ≠ 0 ∧ x.review ≠ 1 ∧ x.review ≠ 2 := by
  unfold classify
  split <;> simp_all
  split <;> simp_all

end Audit
end RuleGauge

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.LowPrice

@[legal_model] def ruleCK26002002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 1, "一第1段"⟩,
      "采购人应当根据实际工作需要，综合考虑同类项目中标（成交）信息，以及市场供给和产业发展状况，材料、人工等市场价格，行业费用标准等市场调查情况，形成科学、完整、清晰的采购需求，合理设定最高限价，为供应商竞争报价提供基础。未设定最高限价的采购项目，以采购项目预算金额作为最高限价。"⟩
    methods := [.literal, .systematic]
    conclusion := "未设最高限价的以预算金额为最高限价；limit=0 表示已核实未设；限价合法须在预算内（87号令第12条），合法时“超预算或超限价”（第63条第4项）与“超2号限价”是同一个数"
    scopeNote := "仅剩判断：采购需求是否科学、完整、清晰，最高限价是否合理设定（同类项目中标信息、市场调查等）；是否设了限价是外部事实，未核实时不得当作未设"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 2, "二(一)3"⟩,
      "3.投标（响应）报价低于采购项目最高限价45%的，即投标（响应）报价<采购项目最高限价×45%；"⟩, .relatedProvision, "最高限价×比例，严格小于，未设限价用预算；设了合法限价只会减少第3项触发"⟩] }
  @RuleGauge.Audit.Standards.ceiling

@[legal_model] def ruleCK26002010 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 2, "二(一)比例上调段"⟩,
      "采购人可以结合具体项目实际情况，提高上述第1项至第3项中启动异常低价投标（响应）审查的数值标准，但是最高不得超过65%。"⟩
    methods := [.literal, .systematic]
    conclusion := "前三项比例只能上调且最高65%；上调只会增加触发；前三项比例各自只能从50/50/45上调且不超过65；合法比例触发的至少包括默认比例触发的；评审时改比例被判出"
    scopeNote := "仅剩判断：是否“结合具体项目实际情况”提高数值标准及提高多少" }
  @RuleGauge.Audit.Standards.legalWindow

@[legal_model] def ruleCK26002007 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 2, "二(一)2"⟩,
      "2.投标（响应）报价低于通过符合性审查的次低报价供应商投标（响应）报价50%的，即投标（响应）报价<通过符合性审查的次低报价供应商投标（响应）报价×50%；"⟩
    methods := [.literal, .systematic]
    conclusion := "次低报价×比例，按供应商计次，另给去重口径作对照；按供应商计次时只有唯一最低价可能触发第2项"
    scopeNote := "仅剩判断：最低价并列时按供应商计次还是按不同价格去重（原文未定，两口径并列，tie_readings_diverge 给出分叉）；同品牌与扣除口径同序句" }
  (
    @RuleGauge.Audit.minimum,
    @RuleGauge.Audit.higher,
    @RuleGauge.Audit.second)

@[legal_model] def ruleCK26002006 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 2, "二(一)1"⟩,
      "1.投标（响应）报价低于全部通过符合性审查供应商投标（响应）报价平均值50%的，即投标（响应）报价<全部通过符合性审查供应商投标（响应）报价平均值×50%；"⟩
    methods := [.literal, .systematic]
    conclusion := "全部通过符合性审查者原报价均值×比例，严格小于，含被查者本人，同品牌逐家计入；均值含被查者本人，比只与其他人均值比更难触发"
    scopeNote := "仅剩判断：各供应商是否通过符合性审查（上游评审结论）、同品牌是否按87号令第31条按一家计算（原文未明，待律师判断）；报价扣除前后口径同序句" }
  @RuleGauge.Audit.facts

@[legal_model] def ruleCK26002005 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 2, "二(一)序句"⟩,
      "（一）采购人应当在采购文件中明确，政府采购评审中出现下列情形之一的，评审委员会应当启动异常低价投标（响应）审查程序："⟩
    methods := [.literal, .systematic]
    conclusion := "四项任一命中即启动审查；待审时不出基准价和排名；采购文件须载明启动比例，评审时所用比例须与文件一致"
    scopeNote := "仅剩判断：报价按政策扣除前还是扣除后比较（原文只写“投标（响应）报价”，两种读法结论不同且两个方向都有——扣除前不触发而扣除后触发、扣除前触发而扣除后不触发（price_basis_diverges、price_basis_both_ways），哪种口径触发更少无一般结论，待律师判断）；采购文件未载明启动条件时评审委员会是否仍按默认比例审查原文未写，返回 none"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 2, "二(一)1"⟩,
      "1.投标（响应）报价低于全部通过符合性审查供应商投标（响应）报价平均值50%的，即投标（响应）报价<全部通过符合性审查供应商投标（响应）报价平均值×50%；"⟩, .relatedProvision, "全部通过符合性审查者原报价均值×比例，严格小于，含被查者本人，同品牌逐家计入；均值含被查者本人，比只与其他人均值比更难触发"⟩,
      ⟨⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 2, "二(一)2"⟩,
      "2.投标（响应）报价低于通过符合性审查的次低报价供应商投标（响应）报价50%的，即投标（响应）报价<通过符合性审查的次低报价供应商投标（响应）报价×50%；"⟩, .relatedProvision, "次低报价×比例，按供应商计次，另给去重口径作对照；按供应商计次时只有唯一最低价可能触发第2项"⟩,
      ⟨⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 2, "二(一)3"⟩,
      "3.投标（响应）报价低于采购项目最高限价45%的，即投标（响应）报价<采购项目最高限价×45%；"⟩, .relatedProvision, "最高限价×比例，严格小于，未设限价用预算；设了合法限价只会减少第3项触发"⟩,
      ⟨⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 2, "二(一)4"⟩,
      "4.评审委员会基于专业判断，认为供应商报价过低，有可能影响产品质量或者不能诚信履约的其他情形。"⟩, .relatedProvision, "专业判断作外部布尔输入，命中即启动；第4项单独即可启动，前三项均未命中不决定第4项"⟩,
      ⟨⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 2, "二(二)第1段"⟩,
      "（二）评审委员会启动异常低价投标（响应）审查后，属于前述第1项至第4项情形的，应当要求相关供应商在评审现场合理的时间内对投标（响应）价格作出解释，提供项目具体成本测算等与报价合理性相关的书面说明及必要的证明材料，包括但不限于原材料成本、人工成本、制造费用等，给予相关供应商的合理时间一般不少于30分钟。其中，属于第3项情形，供应商已随投标（响应）文件一并提交相关书面说明及必要的证明材料的，在评审现场可不再重复提交。"⟩, .relatedProvision, "触发后先给说明机会；未审结不认定无效、不出排名；每个触发者都须被要求说明；30分钟及以上必合规，少于30分钟须有例外认定；免重复提交只适用第3项"⟩,
      ⟨⟨⟨.pending "procurement-ck26002" "关于推动解决政府采购异常低价问题的通知", "2026-02-01", 2, "二(二)第2段"⟩,
      "评审委员会依据专业经验，参考同类项目中标（成交）价格、类似产品市场价格水平、行业人工费用标准、国家有关部门指导行业协会发布的行业平均成本等情况，对报价合理性进行判断。投标（响应）供应商不能提供书面说明、证明材料，或者提供的书面说明、证明材料不能证明其报价合理性的，评审委员会应当将其作为无效投标（响应）处理。"⟩, .relatedProvision, "不能提供说明或不能证明合理的作无效投标，剔出有效名单后再算基准价；恰好两种情形作无效：不能提供说明材料，或提供了但不能证明合理；说明期限未到不得作无效"⟩,
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 60, "条文"⟩,
      "评标委员会认为投标人的报价明显低于其他通过符合性审查投标人的报价，有可能影响产品质量或者不能诚信履约的，应当要求其在评标现场合理的时间内提供书面说明，必要时提交相关证明材料；投标人不能证明其报价合理性的，评标委员会应当将其作为无效投标处理。"⟩, .companionNorm, "委员会认为明显低价时先要求说明，不能证明合理才作无效投标；与财库〔2026〕2号第4项一并作外部专业判断输入"⟩] }
  (
    @RuleGauge.Audit.Flags.code,
    @RuleGauge.Audit.flags,
    @RuleGauge.Audit.classify)

end RuleGauge.Sources.LowPrice
