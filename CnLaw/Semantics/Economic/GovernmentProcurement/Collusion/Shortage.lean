-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Collusion.Effect
import CnLaw.Semantics.Economic.GovernmentProcurement.Fulfil.Procedure
import CnLaw.Semantics.Economic.GovernmentProcurement.Abandon.Count
import CnLaw.Semantics.Economic.GovernmentProcurement.Tender.Award

/-! 串通导致投标无效后的人数衔接。

`survivors` 的 `pool` 是除串通外已通过资格审查和符合性审查、且**已按 MOF87-031 处理过
同品牌**的投标人：`survivors` 只扣串通无效的投标，不读品牌。适用第31条（单一产品或核心
产品同品牌）时，调用方要么先按第31条剔除或合并，要么改用 `countAfter`，它在串通认定后
直接复用 `Abandon.effectiveCount` 按品牌计数。

串通认定后剩下的有效家数，作为 `Tender.routeShortage`（MOF87-043）的 `conforming` 参数和
`Fulfil.mustAbort`（GPL-036 第（一）项）的 `responsive` 参数。这是模型约定：条文没有明说
"因串通无效的投标是否还算通过符合性审查或作出实质响应"，见 `stage_gap`。 -/
namespace RuleGauge.Collusion

/-- 串通认定后仍有效的投标人。 -/
@[legal_model] def survivors (c : Case) (pool : List Nat) : List Nat :=
  pool.filter fun s => !(effect c none s).bidInvalid

/-- 因 MOF87-036/037 投标无效的投标人。 -/
@[legal_model] def struck (c : Case) (pool : List Nat) : List Nat :=
  pool.filter fun s => (effect c none s).bidInvalid

theorem survivors_add_struck (c : Case) (pool : List Nat) :
    (survivors c pool).length + (struck c pool).length = pool.length := by
  induction pool with
  | nil => rfl
  | cons x xs ih =>
    cases h : (effect c none x).bidInvalid <;>
      simp [survivors, struck, h] at ih ⊢ <;> omega

/-- 中标人的确定与否不影响谁的投标无效。 -/
theorem invalid_ignores_winner (c : Case) (w w' : Option Nat) (s : Nat) :
    (effect c w s).bidInvalid = (effect c w' s).bidInvalid := rfl

@[legal_auxiliary "列表、计数或整数比较的推导，命题本身不作个案判断。"]
theorem two_le_length {a b : Nat} {l : List Nat} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) :
    2 ≤ l.length := by
  match l, ha, hb with
  | [x], ha, hb =>
    simp at ha hb
    exact absurd (ha.trans hb.symm) ne
  | _ :: _ :: _, _, _ => simp

/-- 一条已认定的第37条事实涉及池中两名不同投标人，有效投标至少减少两家。 -/
theorem pair_strikes_two (c : Case) (pool : List Nat) (l : Link) (hl : l ∈ c.links)
    (he : l.established = true) (a b : Nat) (ha : a ∈ l.bidders) (hb : b ∈ l.bidders)
    (ne : a ≠ b) (ta : a ∈ c.bidders) (tb : b ∈ c.bidders) (t : c.tender = true)
    (pa : a ∈ pool) (pb : b ∈ pool) :
    (survivors c pool).length + 2 ≤ pool.length := by
  obtain ⟨ia, ib⟩ := deemed_both c l hl he a b ha hb ne ta tb t none
  have : 2 ≤ (struck c pool).length :=
    two_le_length (a := a) (b := b) (by simp [struck, pa, ia]) (by simp [struck, pb, ib]) ne
  have := survivors_add_struck c pool
  omega

/-- 串通认定后有效投标不足三家：MOF87-043 不再"继续评标"。 -/
theorem shortage_route (c : Case) (pool : List Nat) (filed qualified : Nat)
    (h : (survivors c pool).length < 3) (atThreshold cancelled faulty switch : Bool) :
    Tender.routeShortage filed qualified (survivors c pool).length
      atThreshold cancelled faulty switch ≠ .proceed := by
  have sf : Tender.shortfall filed qualified (survivors c pool).length = true := by
    simp [Tender.shortfall, h]
  simp only [Tender.routeShortage, sf]
  repeat' split
  all_goals simp_all

/-- 同上，GPL-036 第（一）项：实质响应的供应商不足三家，应予废标。 -/
theorem shortage_abort (c : Case) (pool : List Nat) (eligible : Nat)
    (h : (survivors c pool).length < 3) (unfair over cannotPay cancelled : Bool) :
    Fulfil.mustAbort ⟨eligible, (survivors c pool).length, unfair, over, cannotPay, cancelled⟩ =
      true := by
  simp [Fulfil.mustAbort, h]

/-- 有效投标仍不少于三家时，串通本身不自动导致废标；是否属 GPL-036 第（二）项
    "影响采购公正的违法、违规行为"由外部认定 (`unfair`)。 -/
theorem enough_left_no_auto_abort (c : Case) (pool : List Nat) (eligible : Nat)
    (he : 3 ≤ eligible) (h : 3 ≤ (survivors c pool).length) (unfair : Bool) :
    Fulfil.mustAbort ⟨eligible, (survivors c pool).length, unfair, false, false, false⟩ =
      unfair := by
  have : ¬ (eligible < 3 ∨ (survivors c pool).length < 3) := by omega
  simp [Fulfil.mustAbort, this]

/-- 按构造：`survivors` 只扣串通无效的投标，不读同品牌名单。它不处理 MOF87-031：
    同品牌在最低评标价法下使未选定者投标无效（`bidVoid`），两种方法下有效家数都按品牌计
    （`countAfter`、`brand_counts_as_one`）。 -/
theorem brand_keeps_survivors (c : Case) (pairs : List (Nat × Nat)) (pool : List Nat) :
    survivors { c with sameBrand := pairs } pool = survivors c pool := rfl

/-! ### MOF87-031 同品牌 -/

/-- MOF87-031 下一个投标人的投标是否仍有效。`chosen`：它是同品牌（单一产品或核心产品）
    通过两审的投标人中被选定的那一家，品牌唯一者为是；外部输入。最低评标价法：报价最低者参加
    评标，同价按招标文件或随机确定，"其他投标无效"。综合评分法：按一家计算，得分最高者获得
    推荐资格，其他同品牌投标人"不作为中标候选人"，投标本身不被宣告无效。 -/
@[legal_model] def brandValid (m : Tender.Method) (chosen : Bool) : Bool := m == .comprehensive || chosen

/-- MOF87-031：能否作为中标候选人。两种方法下都只有被选定者能。 -/
@[legal_model] def brandCandidate (chosen : Bool) : Bool := chosen

/-- 投标最终是否无效：串通（MOF87-036/037），或最低评标价法下同品牌未被选定（MOF87-031）。 -/
@[legal_model] def bidVoid (c : Case) (m : Tender.Method) (chosen : Bool) (s : Nat) : Bool :=
  (effect c none s).bidInvalid || !brandValid m chosen

/-- 只有同品牌、没有串通事实时：最低评标价法下同品牌未选定者投标无效，综合评分法下投标仍有效
    （但 `brandCandidate` 为否）。修正前文档说"同品牌不是投标无效事由"，对最低评标价法是错的。 -/
theorem same_brand_void (m : Route.Method) (r : Bool) (bs : List Nat) (pairs : List (Nat × Nat))
    (em : Tender.Method) (chosen : Bool) (s : Nat) :
    bidVoid { method := m, inReview := r, bidders := bs, sameBrand := pairs } em chosen s =
      (em == .lowest && !chosen) := by
  have := same_brand_alone m r bs pairs (fun _ _ => 0) none s
  simp only [bidVoid, this]
  cases em <;> cases chosen <;> rfl

/-- 综合评分法下第31条从不使投标无效：投标效力只看串通认定。 -/
theorem comprehensive_keeps_bid (c : Case) (chosen : Bool) (s : Nat) :
    bidVoid c .comprehensive chosen s = (effect c none s).bidInvalid := by
  simp [bidVoid, brandValid]

/-- 串通认定后、再按 MOF87-031 计的有效家数：扣掉串通无效的投标后，直接用
    `Abandon.effectiveCount`（`merge`：第31条适用；`top`：MOF87-063(4) 的价格上限）。
    两种评标方法下同品牌都只算一家：最低评标价法其余投标无效，综合评分法按一家计算。 -/
@[legal_model] def countAfter (c : Case) (merge : Bool) (top : Nat) (xs : List Abandon.Tenderer) : Nat :=
  Abandon.effectiveCount merge top (xs.filter fun t => !(effect c none t.id).bidInvalid)

/-- 没有人因串通无效时，与 Abandon/Count 的计数完全一致。 -/
theorem countAfter_clean (c : Case) (merge : Bool) (top : Nat) (xs : List Abandon.Tenderer)
    (h : ∀ t ∈ xs, (effect c none t.id).bidInvalid = false) :
    countAfter c merge top xs = Abandon.effectiveCount merge top xs := by
  have : xs.filter (fun t => !(effect c none t.id).bidInvalid) = xs := by
    rw [List.filter_eq_self]
    intro t ht
    simp [h t ht]
  simp [countAfter, this]

/-- 串通认定只会减少有效家数：不超过未扣串通时通过两审和限价的投标人数。 -/
theorem countAfter_le (c : Case) (merge : Bool) (top : Nat) (xs : List Abandon.Tenderer) :
    countAfter c merge top xs ≤ (Abandon.validPool top xs).length := by
  have h1 := (Abandon.count_chain merge top
    (xs.filter fun t => !(effect c none t.id).bidInvalid)).1
  have h2 : (Abandon.validPool top (xs.filter fun t => !(effect c none t.id).bidInvalid)).length ≤
      (Abandon.validPool top xs).length := by
    simp only [Abandon.validPool, List.filter_filter]
    apply Abandon.filter_length_mono
    intro a ha
    simp only [Bool.and_eq_true] at ha
    exact ha.1
  exact Nat.le_trans h1 h2

/-- 有效家数不足三家（按品牌计），MOF87-043 的路由不再是继续评标。 -/
theorem countAfter_route (c : Case) (merge : Bool) (top : Nat) (xs : List Abandon.Tenderer)
    (filed qualified : Nat) (h : countAfter c merge top xs < 3)
    (atThreshold cancelled faulty switch : Bool) :
    Tender.routeShortage filed qualified (countAfter c merge top xs)
      atThreshold cancelled faulty switch ≠ .proceed := by
  have sf : Tender.shortfall filed qualified (countAfter c merge top xs) = true := by
    simp [Tender.shortfall, h]
  simp only [Tender.routeShortage, sf]
  repeat' split
  all_goals simp_all

/-- 反向检验：三家都通过两审、无任何串通事实，1、2 同品牌。串通认定后仍是三家
    （`survivors`），但按第31条：最低评标价法下 2 未被选定、投标无效，只剩 1、3；综合评分法下
    三家投标都有效，按一家计仍是两家。两种方法下有效家数都是 2，与 `countAfter` 一致，
    不足三家，MOF87-043 不再继续评标。 -/
theorem brand_counts_as_one :
    let c : Case := { method := .publicTender, inReview := true, bidders := [1, 2, 3],
                      sameBrand := [(1, 2)] }
    let xs : List Abandon.Tenderer :=
      [⟨1, 7, true, true, 50⟩, ⟨2, 7, true, true, 60⟩, ⟨3, 8, true, true, 50⟩]
    let chosen : Nat → Bool := fun s => s != 2
    survivors c [1, 2, 3] = [1, 2, 3] ∧
    ([1, 2, 3].filter fun s => !bidVoid c .lowest (chosen s) s) = [1, 3] ∧
    ([1, 2, 3].filter fun s => !bidVoid c .comprehensive (chosen s) s) = [1, 2, 3] ∧
    ([1, 2, 3].filter fun s => brandCandidate (chosen s)) = [1, 3] ∧
    countAfter c true 100 xs = 2 ∧ countAfter c false 100 xs = 3 ∧
    Tender.routeShortage 3 3 (countAfter c true 100 xs) true false false false ≠ .proceed := by
  decide +kernel

/-- 算例：三家投标，1、2 保证金从同一账户转出。3 无辜且投标有效，但本轮只剩一家。
    在公开招标数额标准以上、未取消、文件无问题、未申请变更方式时，结果为不得自动转方式。 -/
theorem bond_account_example :
    let c : Case := { method := .publicTender, inReview := true, bidders := [1, 2, 3],
                      links := [⟨.sameBondAccount, [1, 2], true⟩] }
    survivors c [1, 2, 3] = [3] ∧
    Tender.routeShortage 3 3 (survivors c [1, 2, 3]).length true false false false =
      .noAutomaticSwitch := by
  decide +kernel

/-- 空档：三家都通过符合性审查后才在评标中发现 1、2 视为串通。按 MOF87-043 字面上
    "通过符合性审查的投标人"计数仍为 3，路由为继续；按 GPL-036 第（一）项"作实质响应的
    供应商"并以剩余有效投标计，则应废标。两条的计数时点不一致，条文没有衔接。 -/
theorem stage_gap :
    let c : Case := { method := .publicTender, inReview := true, bidders := [1, 2, 3],
                      links := [⟨.sameBondAccount, [1, 2], true⟩] }
    Tender.routeShortage 3 3 3 true false false false = .proceed ∧
    Fulfil.mustAbort ⟨3, (survivors c [1, 2, 3]).length, false, false, false, false⟩ = true := by
  decide +kernel

end RuleGauge.Collusion

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Collusion.Shortage

@[legal_model] def ruleMOF87037 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 37, "条文"⟩,
      "有下列情形之一的，视为投标人串通投标，其投标无效：（一）不同投标人的投标文件由同一单位或者个人编制；（二）不同投标人委托同一单位或者个人办理投标事宜；（三）不同投标人的投标文件载明的项目管理成员或者联系人员为同一人；（四）不同投标人的投标文件异常一致或者投标报价呈规律性差异；（五）不同投标人的投标文件相互混装；（六）不同投标人的投标保证金从同一单位或者个人的账户转出。"⟩
    methods := [.literal, .systematic]
    conclusion := "六项（第四项两支）客观事实对不同投标人视为串通、投标无效且不需证明意思联络、只及于同处事实的投标人、仅适用招标、与不足三家衔接"
    scopeNote := "六项事实及“异常”“规律性”为外部认定，不得用相似度替代；仅因本条投标无效的中标人其中标结果效力三部规范未直接规定"
    supporting := [
      ⟨⟨⟨.registered "cn_05_032", "2014-08-31", 36, "条文"⟩,
      "在招标采购中，出现下列情形之一的，应予废标：（一）符合专业条件的供应商或者对招标文件作实质响应的供应商不足三家的；（二）出现影响采购公正的违法、违规行为的；（三）投标人的报价均超过了采购预算，采购人不能支付的；（四）因重大变故，采购任务取消的。废标后，采购人应当将废标理由通知所有投标人。"⟩, .companionNorm, "招标采购四类废标事由按截止、开标后、评标三个检查点判定；向全体投标人告知理由"⟩] }
  (
    @RuleGauge.Collusion.survivors,
    @RuleGauge.Collusion.struck,
    @RuleGauge.Collusion.brandValid,
    @RuleGauge.Collusion.brandCandidate,
    @RuleGauge.Collusion.bidVoid,
    @RuleGauge.Collusion.countAfter)

end RuleGauge.Sources.Collusion.Shortage
