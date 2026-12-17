-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Deepen.Policy

/-!
External texts behind four rows of `data/government_procurement/coverage.csv`
(CK2046-002, CK2046-025, CK17141-007, CK1909-006). Official texts, read 2026-12-13:

* 工信部联企业〔2011〕300号《中小企业划型标准规定》（2011-06-18；第十条"自发布之日起执行"），
  工业和信息化部 https://www.miit.gov.cn/zwgk/zcwj/wjfb/tz/art/2011/art_b46ab2e9d8484bbd9bea0f2dd1b7761a.html
  第四条（一）至（十六）逐项与国务院公报2012年第2号核对一致
  https://www.gov.cn/gongbao/content/2012/content_2041870.htm
  2021年4月工信部、统计局的《修订征求意见稿》未见正式印发，不采用；300号仍为现行标准。
* 财库〔2011〕181号《政府采购促进中小企业发展暂行办法》第二、四、五、六、十八条（2012-01-01施行）
  https://www.ccgp.gov.cn/zcfg/mof/201310/t20131029_3587673.shtml
  由财库〔2020〕46号第二十五条自2021-01-01废止
  https://www.mof.gov.cn/gkml/caizhengwengao/wg2021/wg202101/202106/P020210604558958027276.pdf
* 财库〔2017〕141号第三条、第七条 https://www.ccgp.gov.cn/zcfg/mof/201709/t20170904_8787205.htm
* 财库〔2019〕9号第六条 https://www.ccgp.gov.cn/zcfg/mof/201902/t20190213_11628855.htm
* 第二十四期节能清单 财库〔2018〕73号（2018-08-10）
  https://www.ccgp.gov.cn/zcfg/mof/201808/t20180816_10491856.htm
* 第二十三期节能清单 财库〔2018〕17号（2018-01-26）
  https://www.ccgp.gov.cn/zcfg/mof/201802/t20180205_9557312.htm
* 第二十二期环境标志清单 财库〔2018〕70号（2018-08-02）
  https://www.ccgp.gov.cn/zcfg/mof/201808/t20180813_10460452.htm
* 第二十一期环境标志清单 财库〔2018〕19号（2018-01-30）
  https://www.ccgp.gov.cn/zcfg/mof/201802/t20180205_9554411.htm

Facts (industry, statistics, trademark owner, investment relations, list contents)
stay inputs. Dates are yyyymmdd keys; money in yuan.
-/
namespace RuleGauge.Extern.Policy

open RuleGauge.Fulfil (Sector Size)
open RuleGauge.Policy (Marks Tier Channel Schedule Band Catalogue Listing inBand band grant)
open RuleGauge.Deepen.Policy (SmeFacts SmeStatus smeStatus)

/-! ## 300号: industry size standards (CK2046-002) -/

/-- 300号第三条、第四条（一）至（十六）的十六类行业。所属行业是外部输入
    （46号第12条第六项由采购文件明确；300号第六条"本规定以外的行业参照本规定"套哪一类亦属判断）。 -/
@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive Industry where
  | farming | industrial | construction | wholesale | retail | transport
  | warehousing | postal | lodging | catering | telecom | software
  | realEstate | property | leasing | other
  deriving DecidableEq, Repr

/-- 300号第二条三项指标：从业人员（人）、营业收入（元）、资产总额（元）。
    第五条：以统计部门的统计数据为依据（数据本身是输入）。 -/
@[legal_model] structure Indicators where
  staff : Nat := 0
  revenue : Nat := 0
  assets : Nat := 0
  deriving DecidableEq, Repr

@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive Measure where | staff | revenue | assets
  deriving DecidableEq, Repr

/-- Thresholds are written in persons or 万元. -/
@[legal_model] def Measure.unit : Measure → Nat
  | .staff => 1
  | _ => 10000

@[legal_model] def Indicators.get (x : Indicators) : Measure → Nat
  | .staff => x.staff
  | .revenue => x.revenue
  | .assets => x.assets

/-- "t 及以上" on one measure. "t 以下" is its negation: 300号 pairs "20人及以上…为小型"
    with "20人以下…为微型", so here 以下 excludes the number itself. -/
@[legal_model] def reach (m : Measure) (t : Nat) (x : Indicators) : Bool := decide (t * m.unit ≤ x.get m)

/-- One industry line of 300号第四条: two measures and three threshold pairs.
    `cap`: "…以下或…以下的为中小微型企业"; `mid`: "…及以上，且…及以上的为中型企业";
    `low`: the same for 小型. An industry with one measure (农林牧渔业: 营业收入;
    其他未列明行业: 从业人员) repeats it with the same numbers, so "A 或 A", "A 且 A" are A. -/
@[legal_model] structure SizeStd where
  m1 : Measure
  m2 : Measure
  cap1 : Nat
  cap2 : Nat
  mid1 : Nat
  mid2 : Nat
  low1 : Nat
  low2 : Nat
  deriving DecidableEq, Repr

/-- 300号第四条（一）至（十六），原文数字（人、万元）。 -/
@[legal_model] def sizeStd : Industry → SizeStd
  | .farming      => ⟨.revenue, .revenue, 20000, 20000, 500, 500, 50, 50⟩
  | .industrial   => ⟨.staff, .revenue, 1000, 40000, 300, 2000, 20, 300⟩
  | .construction => ⟨.revenue, .assets, 80000, 80000, 6000, 5000, 300, 300⟩
  | .wholesale    => ⟨.staff, .revenue, 200, 40000, 20, 5000, 5, 1000⟩
  | .retail       => ⟨.staff, .revenue, 300, 20000, 50, 500, 10, 100⟩
  | .transport    => ⟨.staff, .revenue, 1000, 30000, 300, 3000, 20, 200⟩
  | .warehousing  => ⟨.staff, .revenue, 200, 30000, 100, 1000, 20, 100⟩
  | .postal       => ⟨.staff, .revenue, 1000, 30000, 300, 2000, 20, 100⟩
  | .lodging      => ⟨.staff, .revenue, 300, 10000, 100, 2000, 10, 100⟩
  | .catering     => ⟨.staff, .revenue, 300, 10000, 100, 2000, 10, 100⟩
  | .telecom      => ⟨.staff, .revenue, 2000, 100000, 100, 1000, 10, 100⟩
  | .software     => ⟨.staff, .revenue, 300, 10000, 100, 1000, 10, 50⟩
  | .realEstate   => ⟨.revenue, .assets, 200000, 10000, 1000, 5000, 100, 2000⟩
  | .property     => ⟨.staff, .revenue, 1000, 5000, 300, 1000, 100, 500⟩
  | .leasing      => ⟨.staff, .assets, 300, 120000, 100, 8000, 10, 100⟩
  | .other        => ⟨.staff, .staff, 300, 300, 100, 100, 10, 10⟩

/-- 中小微型企业: either measure below its cap ("或"). -/
@[legal_model] def SizeStd.sme (s : SizeStd) (x : Indicators) : Bool :=
  !reach s.m1 s.cap1 x || !reach s.m2 s.cap2 x

/-- 中型的指标条件: both measures at or above the medium floor ("且"). -/
@[legal_model] def SizeStd.mediumBand (s : SizeStd) (x : Indicators) : Bool :=
  reach s.m1 s.mid1 x && reach s.m2 s.mid2 x

/-- 小型的指标条件: both measures at or above the small floor ("且"). -/
@[legal_model] def SizeStd.smallBand (s : SizeStd) (x : Indicators) : Bool :=
  reach s.m1 s.low1 x && reach s.m2 s.low2 x

/-- 微型 as the text writes it: either measure below the small floor ("或"). -/
@[legal_model] def SizeStd.microBand (s : SizeStd) (x : Indicators) : Bool :=
  !reach s.m1 s.low1 x || !reach s.m2 s.low2 x

/-- 300号第四条、第七条: outside the SME envelope is large (中型上限即大型下限);
    inside it the highest band whose floors are both met. -/
@[legal_model] def classify (i : Industry) (x : Indicators) : Size :=
  if !(sizeStd i).sme x then .large
  else if (sizeStd i).mediumBand x then .medium
  else if (sizeStd i).smallBand x then .small
  else .micro

/-- Every industry line is ordered: small floor ≤ medium floor ≤ SME cap, on both measures. -/
theorem std_ordered (i : Industry) :
    (sizeStd i).low1 ≤ (sizeStd i).mid1 ∧ (sizeStd i).mid1 ≤ (sizeStd i).cap1 ∧
    (sizeStd i).low2 ≤ (sizeStd i).mid2 ∧ (sizeStd i).mid2 ≤ (sizeStd i).cap2 := by
  cases i <;> decide

theorem reach_mono {m : Measure} {t t' : Nat} {x : Indicators} (h : t ≤ t')
    (r : reach m t' x = true) : reach m t x = true := by
  simp only [reach, decide_eq_true_eq] at *
  exact Nat.le_trans (Nat.mul_le_mul_right _ h) r

/-- `classify` as a function of the six threshold tests, for case analysis. -/
@[legal_model] def sizeOf6 (c1 c2 d1 d2 l1 l2 : Bool) : Size :=
  if !(!c1 || !c2) then .large
  else if d1 && d2 then .medium
  else if l1 && l2 then .small
  else .micro

theorem classify_eq (i : Industry) (x : Indicators) :
    classify i x =
      sizeOf6 (reach (sizeStd i).m1 (sizeStd i).cap1 x) (reach (sizeStd i).m2 (sizeStd i).cap2 x)
        (reach (sizeStd i).m1 (sizeStd i).mid1 x) (reach (sizeStd i).m2 (sizeStd i).mid2 x)
        (reach (sizeStd i).m1 (sizeStd i).low1 x) (reach (sizeStd i).m2 (sizeStd i).low2 x) := rfl

/-- The text's own definition of 微型 ("…以下或…以下") coincides with "SME but neither
    medium nor small": 300号's three bands are exclusive and exhaustive in every industry. -/
theorem micro_iff_text (i : Industry) (x : Indicators) :
    classify i x = .micro ↔ (sizeStd i).microBand x = true := by
  obtain ⟨o1, o2, o3, o4⟩ := std_ordered i
  have core : ∀ c1 c2 d1 d2 l1 l2 : Bool, (d1 = true → l1 = true) → (c1 = true → d1 = true) →
      (d2 = true → l2 = true) → (c2 = true → d2 = true) →
      (sizeOf6 c1 c2 d1 d2 l1 l2 = .micro ↔ (!l1 || !l2) = true) := by decide
  rw [classify_eq]
  exact core _ _ _ _ _ _ (reach_mono o1) (reach_mono o2) (reach_mono o3) (reach_mono o4)

/-- 300号第七条: large exactly when BOTH measures reach the SME cap; one measure below
    its cap is enough to be an SME, however large the other. -/
theorem large_iff (i : Industry) (x : Indicators) :
    classify i x = .large ↔
      reach (sizeStd i).m1 (sizeStd i).cap1 x = true ∧ reach (sizeStd i).m2 (sizeStd i).cap2 x = true := by
  have core : ∀ c1 c2 d1 d2 l1 l2 : Bool,
      (sizeOf6 c1 c2 d1 d2 l1 l2 = .large ↔ c1 = true ∧ c2 = true) := by decide
  rw [classify_eq]
  exact core _ _ _ _ _ _

/-- Small or micro exactly when the medium floors are not both met (the SME cap then
    follows from mid ≤ cap). This is the size limb that 46号第2条 feeds into `smallMicro`. -/
theorem smallMicro_iff_below_mid (i : Industry) (x : Indicators) :
    RuleGauge.Fulfil.smallOrMicro (classify i x) = true ↔ (sizeStd i).mediumBand x = false := by
  obtain ⟨_, o2, _, o4⟩ := std_ordered i
  have core : ∀ c1 c2 d1 d2 l1 l2 : Bool, (c1 = true → d1 = true) → (c2 = true → d2 = true) →
      (RuleGauge.Fulfil.smallOrMicro (sizeOf6 c1 c2 d1 d2 l1 l2) = true ↔ (d1 && d2) = false) := by
    decide
  rw [classify_eq]
  exact core _ _ _ _ _ _ (reach_mono o2) (reach_mono o4)

@[legal_model] def sizeRank : Size → Nat
  | .micro => 0
  | .small => 1
  | .medium => 2
  | .large => 3

@[legal_model] def Indicators.le (x y : Indicators) : Prop :=
  x.staff ≤ y.staff ∧ x.revenue ≤ y.revenue ∧ x.assets ≤ y.assets

theorem reach_up {m : Measure} {t : Nat} {x y : Indicators} (h : x.le y)
    (r : reach m t x = true) : reach m t y = true := by
  obtain ⟨a, b, c⟩ := h
  simp only [reach, decide_eq_true_eq] at *
  cases m <;> simp only [Indicators.get, Measure.unit] at * <;> omega

theorem rank_formula (i : Industry) (x : Indicators) :
    sizeRank (classify i x) =
      if (reach (sizeStd i).m1 (sizeStd i).cap1 x && reach (sizeStd i).m2 (sizeStd i).cap2 x) then 3
      else if (sizeStd i).mediumBand x then 2
      else if (sizeStd i).smallBand x then 1 else 0 := by
  have core : ∀ c1 c2 d1 d2 l1 l2 : Bool, sizeRank (sizeOf6 c1 c2 d1 d2 l1 l2) =
      (if (c1 && c2) then 3 else if (d1 && d2) then 2 else if (l1 && l2) then 1 else 0) := by
    decide
  rw [classify_eq, core]
  rfl

/-- More staff, revenue or assets never yields a smaller type (no industry line inverts). -/
theorem classify_mono (i : Industry) (x y : Indicators) (h : x.le y) :
    sizeRank (classify i x) ≤ sizeRank (classify i y) := by
  rw [rank_formula, rank_formula]
  have u : ∀ m t, reach m t x = true → reach m t y = true := fun _ _ => reach_up h
  have p3 : (reach (sizeStd i).m1 (sizeStd i).cap1 x && reach (sizeStd i).m2 (sizeStd i).cap2 x) = true →
      (reach (sizeStd i).m1 (sizeStd i).cap1 y && reach (sizeStd i).m2 (sizeStd i).cap2 y) = true := by
    simp only [Bool.and_eq_true]; exact fun ⟨a, b⟩ => ⟨u _ _ a, u _ _ b⟩
  have p2 : (sizeStd i).mediumBand x = true → (sizeStd i).mediumBand y = true := by
    simp only [SizeStd.mediumBand, Bool.and_eq_true]; exact fun ⟨a, b⟩ => ⟨u _ _ a, u _ _ b⟩
  have p1 : (sizeStd i).smallBand x = true → (sizeStd i).smallBand y = true := by
    simp only [SizeStd.smallBand, Bool.and_eq_true]; exact fun ⟨a, b⟩ => ⟨u _ _ a, u _ _ b⟩
  have core : ∀ a b c d e f : Bool, (a = true → b = true) → (c = true → d = true) →
      (e = true → f = true) →
      (if a then 3 else if c then 2 else if e then 1 else 0) ≤
        (if b then 3 else if d then 2 else if f then 1 else 0) := by decide
  exact core _ _ _ _ _ _ p3 p2 p1

/-- 工业（二）at the edges. "1000人以下或40000万元以下" is an "或": 999 staff with
    10亿元 revenue is medium, not large. Both caps reached → large. Small/micro edge at
    20人 and 300万元 (以下 excludes the number). -/
theorem industrial_edges :
    classify .industrial { staff := 999, revenue := 1000000000 } = .medium ∧
    classify .industrial { staff := 1000, revenue := 400000000 } = .large ∧
    classify .industrial { staff := 1000, revenue := 399999999 } = .medium ∧
    classify .industrial { staff := 20, revenue := 3000000 } = .small ∧
    classify .industrial { staff := 19, revenue := 3000000 } = .micro ∧
    classify .industrial { staff := 5000, revenue := 2999999 } = .micro := by decide

/-- 建筑业（三）: one measure under the small floor makes a firm micro whatever the
    other: 7亿元 revenue with 299万元 assets is 微型. -/
theorem construction_micro_by_assets :
    classify .construction { revenue := 700000000, assets := 2990000 } = .micro ∧
    classify .construction { revenue := 700000000, assets := 3000000 } = .small ∧
    classify .construction { revenue := 700000000, assets := 50000000 } = .medium ∧
    classify .construction { revenue := 800000000, assets := 800000000 } = .large := by decide

/-- Single-measure lines: 农林牧渔业 ignores staff, 其他未列明行业 ignores money. -/
theorem single_measure_lines :
    classify .farming { staff := 5000, revenue := 5000000 } = .medium ∧
    classify .farming { staff := 1, revenue := 499999 } = .micro ∧
    classify .other { staff := 9, revenue := 10000000000 } = .micro ∧
    classify .other { staff := 10 } = .small ∧
    classify .other { staff := 299, assets := 10000000000 } = .medium ∧
    classify .other { staff := 300 } = .large := by decide

/-- Facts for 46号第2条 with the 300号 numbers: the size is computed, not given. -/
@[legal_model] structure Facts300 where
  domestic : Bool
  industry : Industry
  data : Indicators
  sameHead : Bool := false
  controlled : Bool := false
  individual : Bool := false
  deriving DecidableEq, Repr

/-- Into `Deepen.Policy.SmeFacts` (and from there `SmeFacts.toMarks`); an individual
    business is classified by the same lines (300号第六条, 46号第2条第二款). -/
@[legal_model] def Facts300.toSmeFacts (f : Facts300) : SmeFacts :=
  { domestic := f.domestic, size := classify f.industry f.data, sameHead := f.sameHead,
    controlled := f.controlled, individual := f.individual }

@[legal_model] def Facts300.toMarks (f : Facts300) : Marks := f.toSmeFacts.toMarks

/-- 46号第2条 with 300号: small/micro exactly when established at home, outside the
    proviso, and short of the medium floors. -/
theorem facts_smallMicro_iff (f : Facts300) :
    smeStatus f.toSmeFacts = .smallMicro ↔
      f.domestic = true ∧ f.sameHead = false ∧ f.controlled = false ∧
      (sizeStd f.industry).mediumBand f.data = false := by
  obtain ⟨d, ind, x, s, c, iv⟩ := f
  have k := smallMicro_iff_below_mid ind x
  simp only [Facts300.toSmeFacts, smeStatus]
  generalize classify ind x = z at k
  cases d <;> cases s <;> cases c <;> cases z <;> simp_all [RuleGauge.Fulfil.smallOrMicro]

theorem facts_marks_smallMicro (f : Facts300) :
    f.toMarks.smallMicro = true ↔
      f.domestic = true ∧ f.sameHead = false ∧ f.controlled = false ∧
      (sizeStd f.industry).mediumBand f.data = false :=
  (RuleGauge.Deepen.Policy.toMarks_smallMicro _).trans (facts_smallMicro_iff f)

/-- Reverse check: the micro-by-numbers construction firm above loses small/micro status
    under the proviso (controlled by a large firm) and when set up abroad. -/
theorem micro_numbers_not_enough :
    let x : Indicators := { revenue := 700000000, assets := 2990000 }
    (Facts300.toMarks ⟨true, .construction, x, false, false, false⟩).smallMicro = true ∧
    (Facts300.toMarks ⟨true, .construction, x, false, true, false⟩).smallMicro = false ∧
    (Facts300.toMarks ⟨false, .construction, x, false, false, false⟩).smallMicro = false := by
  decide

/-! ## 181号: the SME price measure for 2012-01-01 … 2020-12-31 (CK2046-025) -/

@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive Regime where | before181 | interim181 | current46
  deriving DecidableEq, Repr

/-- 181号第十八条: 施行 2012-01-01. 46号第二十五条: 施行 2021-01-01, 181号同时废止.
    `d` is the announcement or invitation date: neither text says which date decides;
    the key is the same one `Policy.version` uses. -/
@[legal_model] def regime (d : Nat) : Regime :=
  if d < 20120101 then .before181 else if d < 20210101 then .interim181 else .current46

@[legal_model] def tierRank : Tier → Nat
  | .smallMicro => 0
  | .medium => 1
  | .large => 2

@[legal_model] def worse (a b : Tier) : Tier := if tierRank a ≤ tierRank b then b else a

/-- One supplier (or consortium member) under 181号第二条. `supplier`: its own tier
    (划型, 但书, 68号/141号 deeming: `Marks.tier`). `maker`: tier of the maker of the
    goods it supplies (= `supplier` for works, services or own goods). `bigMark`: the
    goods use a large enterprise's registered trademark (第二条第一款(二)后句).
    `amount`: its 协议合同金额 (第六条第一款). -/
@[legal_model] structure Part181 where
  supplier : Tier
  maker : Tier
  bigMark : Bool := false
  amount : Nat := 0
  deriving DecidableEq, Repr

/-- 181号第二条第一款(二): own goods or goods made by another SME, not under a large
    firm's trademark; 第三款: small/micro supplying medium-made goods counts as medium. -/
@[legal_model] def Part181.tier (p : Part181) : Tier := if p.bigMark then .large else worse p.supplier p.maker

/-- `joint`: 联合体 (第六条 knows consortia only, no subcontracting route).
    `declared`: 第五条第二款 中小企业声明函. `reserved`: 第四条 专门面向中小企业 project
    (第五条 deducts only "对于非专门面向中小企业的项目"). `invested`: 第六条第三款 投资关系. -/
@[legal_model] structure Offer181 where
  joint : Bool := false
  parts : List Part181
  declared : Bool
  reserved : Bool := false
  invested : Bool := false
  deriving DecidableEq, Repr

@[legal_model] def Offer181.total (o : Offer181) : Nat := (o.parts.map (·.amount)).sum

@[legal_model] def Offer181.smallShare (o : Offer181) : Nat :=
  ((o.parts.filter (fun p => p.tier == .smallMicro)).map (·.amount)).sum

/-- 第五条; 第六条第二款 (all members small/micro → the consortium is small/micro). -/
@[legal_model] def Offer181.allSmall (o : Offer181) : Bool :=
  !o.parts.isEmpty && o.parts.all (fun p => p.tier == .smallMicro)

/-- 第六条第一、三款: consortium of 大中型企业或其他组织 with small/micro firms, small/micro
    协议合同金额 30%以上 of the total, no investment relation. -/
@[legal_model] def Offer181.partnerOK (o : Offer181) : Bool :=
  o.joint && !o.invested &&
  o.parts.any (fun p => p.tier != .smallMicro) &&
  o.parts.any (fun p => p.tier == .smallMicro) &&
  decide (0 < o.total ∧ 30 * o.total ≤ 100 * o.smallShare)

@[legal_model] def channel181 (o : Offer181) : Channel :=
  if o.reserved || !o.declared then .none
  else if o.allSmall then .full
  else if o.partnerOK then .partner
  else .none

/-- 181号第五条 6%-10%; 第六条 2%-3%, in basis points; the same for goods, works and services. -/
@[legal_model] def band181 : Channel → Option Band
  | .none => none
  | .full => some ⟨600, 1000⟩
  | .partner => some ⟨200, 300⟩

/-- 第五条第一款: the solicitation "应当……作出规定" a 6%-10% rate (mandatory).
    第六条第一款: the consortium deduction "**可**给予联合体2%-3%" (optional): a
    solicitation that accepts consortia may give 0, or a rate inside 2%-3%; a
    solicitation that accepts none gives 0. (46号第9条第二款 later made it "应当",
    see `Schedule.valid`.)
    已修正（review3 r4 问题2）：原先接受联合体却不给联合体扣除的文件被判违法。 -/
@[legal_model] def valid181 (sc : Schedule) : Bool :=
  inBand (band181 .full) sc.full &&
    (sc.partner == 0 || (sc.partnerUsed && inBand (band181 .partner) sc.partner))

/-- Lawful rates by date: 181号 bands for 2012-01-01 … 2020-12-31, `Schedule.valid`
    (46号/19号) from 2021-01-01, `none` (待核) before 181号 took effect. -/
@[legal_model] def validAt (sc : Schedule) (s : Sector) (d : Nat) : Option Bool :=
  match regime d with
  | .before181 => none
  | .interim181 => some (valid181 sc)
  | .current46 => some (sc.valid s d)

theorem regime_boundary :
    regime 20111231 = .before181 ∧ regime 20120101 = .interim181 ∧
    regime 20201231 = .interim181 ∧ regime 20210101 = .current46 := by decide

theorem validAt_current (sc : Schedule) (s : Sector) (d : Nat) (h : 20210101 ≤ d) :
    validAt sc s d = some (sc.valid s d) := by
  have a : ¬ d < 20120101 := by omega
  have b : ¬ d < 20210101 := by omega
  simp [validAt, regime, a, b]

/-- 181号 has one band for all sectors, so the sector never matters before 2021. -/
theorem validAt_interim (sc : Schedule) (s s' : Sector) (d : Nat)
    (h1 : 20120101 ≤ d) (h2 : d < 20210101) :
    validAt sc s d = some (valid181 sc) ∧ validAt sc s d = validAt sc s' d := by
  have a : ¬ d < 20120101 := by omega
  simp [validAt, regime, a, h2]

/-- Reverse check: before this module a 2015 announcement had no lawful schedule
    (`Schedule.valid` is false before 2021); now 181号 answers it. -/
theorem interim_answers :
    Schedule.valid { full := 600 } .goods 20150601 = false ∧
    validAt { full := 600 } .goods 20150601 = some true ∧
    validAt { full := 500 } .goods 20150601 = some false ∧
    validAt { full := 600, partner := 200, partnerUsed := true } .services 20150601 = some true ∧
    validAt { full := 600 } .goods 20111231 = none := by decide

/-- Works: 181号 6%-10% and 46号 3%-5% share no rate. Every lawful works rate flips
    at 2021-01-01. -/
theorem works_full_disjoint (r : Nat) :
    ¬ (inBand (band181 .full) r = true ∧ inBand (band .y2020 .works .full) r = true) := by
  simp [band181, band, inBand]
  omega

theorem works_rate_flip :
    validAt { full := 600 } .works 20201231 = some true ∧
    validAt { full := 600 } .works 20210101 = some false ∧
    validAt { full := 400 } .works 20201231 = some false ∧
    validAt { full := 400 } .works 20210101 = some true := by decide

/-- Works consortium: 181号 2%-3% and 46号 1%-2% meet only at 2%. -/
theorem works_partner_overlap (r : Nat) :
    (inBand (band181 .partner) r = true ∧ inBand (band .y2020 .works .partner) r = true) ↔
      r = 200 := by
  simp [band181, band, inBand]
  omega

/-- Goods and services: 46号 kept 181号's bands, so a schedule lawful on 2020-12-31 is
    lawful on 2021-01-01 and conversely, except for the one change of wording:
    181号第六条 "可给予" became 46号第9条第二款 "应当……给予" (see `may_becomes_shall`).
    The hypothesis excludes exactly that case (consortia accepted, consortium rate 0). -/
theorem goods_seamless (sc : Schedule) (s : Sector) (hs : s ≠ .works)
    (hp : sc.partnerUsed = false ∨ sc.partner ≠ 0) :
    validAt sc s 20201231 = validAt sc s 20210101 := by
  have e1 : validAt sc s 20201231 = some (valid181 sc) := by simp [validAt, regime]
  have e2 : validAt sc s 20210101 = some (sc.valid s 20210101) := by simp [validAt, regime]
  rw [e1, e2, Option.some.injEq]
  cases s
  case works => exact absurd rfl hs
  all_goals
    by_cases h0 : sc.partner = 0
    · have hu : sc.partnerUsed = false := by simpa [h0] using hp
      simp [hu, h0, valid181, Schedule.valid, RuleGauge.Policy.version, band181, band, inBand]
    · have hb0 : (sc.partner == 0) = false := by simpa using h0
      cases hu : sc.partnerUsed <;>
        simp [hu, hb0, valid181, Schedule.valid, RuleGauge.Policy.version, band181, band, inBand]

/-- 181号第六条 "可给予" vs 46号第9条第二款 "应当……给予". A 2015 goods solicitation
    that accepts consortia but gives them no deduction is lawful (reverse check of
    review3 r4 问题2: the old `valid181` said `some false`); the same clause from
    2021-01-01 is not. A 2%-3% rate is lawful under both. -/
theorem may_becomes_shall :
    validAt { full := 600, partner := 0, partnerUsed := true } .goods 20150601 = some true ∧
    validAt { full := 600, partner := 0, partnerUsed := true } .goods 20201231 = some true ∧
    validAt { full := 600, partner := 0, partnerUsed := true } .goods 20210101 = some false ∧
    validAt { full := 600, partner := 250, partnerUsed := true } .goods 20150601 = some true ∧
    validAt { full := 600, partner := 250 } .goods 20150601 = some false := by decide

/-- Under 181号 a zero consortium rate is lawful for every solicitation whose full rate
    is lawful, whether or not consortia are accepted. -/
theorem partner181_optional (sc : Schedule) (h : inBand (band181 .full) sc.full = true)
    (h0 : sc.partner = 0) : valid181 sc = true := by
  simp [valid181, h, h0]

/-- A lawful 181号 schedule grants 6%-10% to the full channel and at most 3% to
    consortia, always below the full rate. -/
theorem grant181_bounds (sc : Schedule) (h : valid181 sc = true) :
    600 ≤ grant sc .full ∧ grant sc .full ≤ 1000 ∧ grant sc .partner ≤ 300 ∧
      grant sc .partner < grant sc .full := by
  simp only [valid181, band181, inBand, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨f1, f2⟩, p⟩ := h
  rcases p with p | ⟨_, p1, p2⟩
  · simp only [grant, p]; omega
  · simp only [grant]; omega

theorem channel181_exclusive (o : Offer181) : ¬ (o.allSmall = true ∧ o.partnerOK = true) := by
  rintro ⟨a, p⟩
  have hall : ∀ q ∈ o.parts, q.tier = .smallMicro := by
    simp only [Offer181.allSmall, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at a
    exact a.2
  have hany : o.parts.any (fun q => q.tier != .smallMicro) = true := by
    cases h : o.parts.any (fun q => q.tier != .smallMicro) <;> simp_all [Offer181.partnerOK]
  obtain ⟨q, hq, ne⟩ := List.any_eq_true.mp hany
  simp_all

/-- 181号第六条 has no subcontracting route: an offer that is not a consortium never
    reaches the 2%-3% band. -/
theorem solo_never_partner181 (o : Offer181) (h : o.joint = false) : channel181 o ≠ .partner := by
  have np : o.partnerOK = false := by simp [Offer181.partnerOK, h]
  unfold channel181
  split
  · simp
  · split <;> simp [np]

/-- Contrast with 46号第9条第二款: a large/small subcontract offer at 30% gets the
    partner band under 46号 but nothing under 181号; as a consortium it qualifies. -/
theorem subcontract_181_vs_46 :
    let o46 : RuleGauge.Policy.Offer :=
      { form := .sub, declared := true, accepted := true, agreement := true,
        parts := [{ maker := { size := .large }, amount := 70 },
          { maker := { size := .small }, amount := 30 }] }
    let o181 : Offer181 :=
      { declared := true,
        parts := [{ supplier := .large, maker := .large, amount := 70 },
          { supplier := .smallMicro, maker := .smallMicro, amount := 30 }] }
    RuleGauge.Policy.channel o46 = .partner ∧ channel181 o181 = .none ∧
      channel181 { o181 with joint := true } = .partner := by decide

/-- Full channel under 181号 needs every part supplied by a small/micro firm, made by a
    small/micro firm, not under a large firm's trademark (第二条第一款、第三款). -/
theorem full181_needs_small (o : Offer181) (h : channel181 o = .full) (p : Part181)
    (hp : p ∈ o.parts) :
    p.supplier = .smallMicro ∧ p.maker = .smallMicro ∧ p.bigMark = false := by
  have a : o.allSmall = true := by
    unfold channel181 at h
    split at h
    · cases h
    · split at h
      · assumption
      · split at h <;> cases h
  simp only [Offer181.allSmall, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at a
  have t := a.2 p hp
  obtain ⟨s, m, b, _⟩ := p
  cases b <;> cases s <;> cases m <;> simp_all [Part181.tier, worse, tierRank]

/-- Reverse checks of `full181_needs_small`. -/
theorem part181_examples :
    channel181 { declared := true, parts := [{ supplier := .smallMicro, maker := .smallMicro }] } = .full ∧
    channel181 { declared := true, parts := [{ supplier := .smallMicro, maker := .medium }] } = .none ∧
    channel181 { declared := true, parts := [{ supplier := .smallMicro, maker := .smallMicro,
                                                bigMark := true }] } = .none ∧
    channel181 { declared := true, parts := [{ supplier := .large, maker := .smallMicro }] } = .none ∧
    channel181 { declared := false, parts := [{ supplier := .smallMicro, maker := .smallMicro }] } = .none ∧
    channel181 { declared := true, reserved := true,
                 parts := [{ supplier := .smallMicro, maker := .smallMicro }] } = .none := by decide

/-- 第六条第一款 on a two-member consortium: 30%以上 includes 30%. -/
theorem partner181_threshold (big small : Nat) :
    (Offer181.partnerOK
      { joint := true, declared := true,
        parts := [{ supplier := .large, maker := .large, amount := big },
          { supplier := .smallMicro, maker := .smallMicro, amount := small }] }) = true ↔
      0 < big + small ∧ 30 * big ≤ 70 * small := by
  simp [Offer181.partnerOK, Offer181.total, Offer181.smallShare, Part181.tier, worse, tierRank]
  omega

/-- 第六条第三款: an investment relation defeats the consortium band at any share. -/
theorem invested_blocks (o : Offer181) (h : o.invested = true) : o.partnerOK = false := by
  simp [Offer181.partnerOK, h]

/-! ## 141号 during the 181号 years (CK17141-007) -/

/-- A welfare unit (or any supplier) offering its own product, project dated `d`;
    the 141号 mark only counts from 2017-10-01 (`Formal.Policy.marksAt`). -/
@[legal_model] def welfareOffer (d : Nat) (m : Marks) : Offer181 :=
  { declared := true,
    parts := [{ supplier := (RuleGauge.Formal.Policy.marksAt d m).tier,
                maker := (RuleGauge.Formal.Policy.marksAt d m).tier }] }

/-- 141号第三条、第七条 with 181号: from 2017-10-01 to 2020-12-31 a welfare unit of any
    size gets the 181号 full band. -/
theorem welfare_interim_full (d : Nat) (h1 : 20171001 ≤ d) (h2 : d < 20210101)
    (m : Marks) (hw : m.welfare = true) :
    regime d = .interim181 ∧ channel181 (welfareOffer d m) = .full := by
  have hm : RuleGauge.Formal.Policy.marksAt d m = m := by
    simp [RuleGauge.Formal.Policy.marksAt, RuleGauge.Formal.Policy.welfareInForce, h1]
  have ht : m.tier = .smallMicro := by
    simp [Marks.tier, Marks.deemed, hw]
  have a : ¬ d < 20120101 := by omega
  refine ⟨by simp [regime, a, h2], ?_⟩
  simp [welfareOffer, hm, ht, channel181, Offer181.allSmall, Part181.tier, worse, tierRank]

/-- The rate it receives is the 181号 6%-10% the solicitation fixed. -/
theorem welfare_interim_rate (sc : Schedule) (s : Sector) (d : Nat)
    (h1 : 20171001 ≤ d) (h2 : d < 20210101) (hv : validAt sc s d = some true) :
    600 ≤ grant sc .full ∧ grant sc .full ≤ 1000 := by
  have e := (validAt_interim sc s s d (by omega) h2).1
  rw [e] at hv
  have v : valid181 sc = true := by simpa using hv
  exact ⟨(grant181_bounds sc v).1, (grant181_bounds sc v).2.1⟩

/-- Reverse check at the 141号 boundary: a large welfare unit gets nothing on
    2017-09-30 and the full band on 2017-10-01. -/
theorem welfare_181_boundary :
    channel181 (welfareOffer 20170930 { size := .large, welfare := true }) = .none ∧
    channel181 (welfareOffer 20171001 { size := .large, welfare := true }) = .full := by decide

/-! ## Old product lists before 2019-04-01 (CK1909-006) -/

@[legal_auxiliary "转引规范的场景参数，区分核验路径。原文及适用边界见本节对应规则。"]
inductive OldList where | energy23 | energy24 | env21 | env22
  deriving DecidableEq, Repr

/-- 颁布日期 of each notice on ccgp.gov.cn (the notice's own date): 17号 2018-01-26,
    73号 2018-08-10, 19号 2018-01-30, 70号 2018-08-02. -/
@[legal_model] def published : OldList → Nat
  | .energy23 => 20180126
  | .energy24 => 20180810
  | .env21 => 20180130
  | .env22 => 20180802

@[legal_model] def latestList : Catalogue → OldList
  | .energy => .energy24
  | .environment => .env22

@[legal_model] def previousList : Catalogue → OldList
  | .energy => .energy23
  | .environment => .env21

/-- 9号第六条: 自2019年4月1日起执行, 70号、73号同时停止执行. -/
@[legal_model] def stopDate : Nat := 20190401

@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive GreenBasis where
  | lists (periods : List OldList)
  | catalogue
  deriving DecidableEq, Repr

/-- Which recognition basis a project uses. `started`: date the procurement activity
    was 开展 (announcement); `evalFrom`: date it entered 评审. `docChoice`: the period the
    solicitation names, if any.
    73号/70号第四条 (same in 17号/19号): an activity started after the notice was
    published applies the new list; one started before but not yet in evaluation applies
    the list the solicitation names (上期或本期), or either if it names none
    (可同时执行). An activity already in evaluation is not reached by the new notice
    and keeps the list it started under. Started on the publication day counts as
    after. 9号第六条 gives no transition for an activity started before 2019-04-01
    and evaluated after: `none` (待核). Activities started before the 23rd/21st
    lists: `none` (earlier periods not modelled). -/
@[legal_model] def greenBasis (c : Catalogue) (started evalFrom : Nat) (docChoice : Option OldList) :
    Option GreenBasis :=
  if stopDate ≤ started then some .catalogue
  else if stopDate ≤ evalFrom then none
  else if published (latestList c) ≤ started then some (.lists [latestList c])
  else if published (previousList c) ≤ started then
    if evalFrom < published (latestList c) then some (.lists [previousList c])
    else match docChoice with
      | some l => if l = latestList c ∨ l = previousList c then some (.lists [l]) else none
      | none => some (.lists [previousList c, latestList c])
  else none

/-- From 2019-04-01 the 9号 regime, in agreement with `Formal.Policy.greenRegime`. -/
theorem catalogue_agrees (c : Catalogue) (st ev : Nat) (ch : Option OldList)
    (h : stopDate ≤ st) :
    greenBasis c st ev ch = some .catalogue ∧
      RuleGauge.Formal.Policy.greenRegime st = .catalogue := by
  refine ⟨by simp [greenBasis, h], ?_⟩
  have : ¬ st < 20190401 := by simp [stopDate] at h; omega
  simp [RuleGauge.Formal.Policy.greenRegime, this]

/-- Old lists are used only by activities both started and evaluated before 2019-04-01,
    i.e. where `Formal.Policy.greenRegime` says `oldLists`. -/
theorem lists_before_stop (c : Catalogue) (st ev : Nat) (ch : Option OldList)
    (ps : List OldList) (h : greenBasis c st ev ch = some (.lists ps)) :
    st < stopDate ∧ ev < stopDate ∧ RuleGauge.Formal.Policy.greenRegime st = .oldLists := by
  unfold greenBasis at h
  by_cases a : stopDate ≤ st
  · simp [a] at h
  · by_cases b : stopDate ≤ ev
    · simp [a, b] at h
    · have : st < 20190401 := by simp [stopDate] at a; omega
      exact ⟨by omega, by omega, by simp [RuleGauge.Formal.Policy.greenRegime, this]⟩

/-- Gap: 9号第六条 stops the 24th/22nd lists on 2019-04-01 without saying what an
    activity started before and evaluated after uses; its start date points to the old
    lists, its evaluation date to the catalogue. -/
theorem transition_1904_silent (c : Catalogue) (ch : Option OldList) :
    greenBasis c 20190320 20190410 ch = none ∧
    RuleGauge.Formal.Policy.greenRegime 20190320 = .oldLists ∧
    RuleGauge.Formal.Policy.greenRegime 20190410 = .catalogue := by
  refine ⟨by simp [greenBasis, stopDate], by decide, by decide⟩

/-- 2019-04-01 前开展、此后评审的采购活动用什么认定依据。 -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive Reading1904 where
  /-- 按采购文件载明的清单评审（条例第34条第4款"招标文件中没有规定的评标标准不得作为评审的
      依据"、第41条"根据采购文件规定的…评审标准"），即按尚未评审的活动处理。 -/
  | solicitationList
  /-- 原文未定，`none`（即 `greenBasis` 原样）。 -/
  | undetermined
  /-- 按评审日改用品目清单与认证证书。 -/
  | catalogue
  deriving DecidableEq, Repr

-- 建议口径（律师清单第118条，待律师确认）：2019-04-01前开展、此后评审的项目，按采购文件载明的清单评审；另一读法：`r := .catalogue` 或 `.undetermined`
@[legal_model] def greenBasisD (c : Catalogue) (started evalFrom : Nat) (docChoice : Option OldList)
    (r : Reading1904 := .solicitationList) : Option GreenBasis :=
  if started < stopDate && stopDate ≤ evalFrom then
    match r with
    | .solicitationList => greenBasis c started (stopDate - 1) docChoice
    | .undetermined => none
    | .catalogue => some .catalogue
  else greenBasis c started evalFrom docChoice

/-- 跨日窗口以外，口径参数不起作用，与 `greenBasis` 相同。 -/
theorem greenBasisD_outside (c : Catalogue) (st ev : Nat) (ch : Option OldList) (r : Reading1904)
    (h : ¬ (st < stopDate ∧ stopDate ≤ ev)) : greenBasisD c st ev ch r = greenBasis c st ev ch := by
  have : (decide (st < stopDate) && decide (stopDate ≤ ev)) = false := by
    simpa [Bool.and_eq_true, decide_eq_true_eq] using h
  simp [greenBasisD, this]

/-- 第四条前句: started after publication → the new period only; a solicitation naming
    the old period cannot keep it (reverse check against the 未约定 window). -/
theorem after_publication_latest_only (c : Catalogue) (st ev : Nat) (ch : Option OldList)
    (h1 : published (latestList c) ≤ st) (h2 : ev < stopDate) (h3 : st < stopDate) :
    greenBasis c st ev ch = some (.lists [latestList c]) := by
  have a : ¬ stopDate ≤ st := by omega
  have b : ¬ stopDate ≤ ev := by omega
  simp [greenBasis, a, b, h1]

theorem window_examples :
    greenBasis .energy 20180801 20180820 none = some (.lists [.energy23, .energy24]) ∧
    greenBasis .energy 20180801 20180820 (some .energy23) = some (.lists [.energy23]) ∧
    greenBasis .energy 20180801 20180805 none = some (.lists [.energy23]) ∧
    greenBasis .energy 20180810 20180820 (some .energy23) = some (.lists [.energy24]) ∧
    greenBasis .environment 20180801 20180820 none = some (.lists [.env21, .env22]) ∧
    greenBasis .environment 20180802 20180820 none = some (.lists [.env22]) ∧
    greenBasis .energy 20180801 20180820 (some .env22) = none ∧
    greenBasis .energy 20180101 20180110 none = none := by decide

/-- One product model against one period, read off that period's 附件1 (input):
    `listed`: the model is on the list; `star`: its 品目 bears ★ (energy lists). -/
@[legal_model] structure OldEntry where
  listed : Bool
  star : Bool := false
  deriving DecidableEq, Repr

/-- 73号/17号第一、二条 and 70号/19号第一、二条: listed → priority (★ energy → mandatory),
    unlisted → neither. One listing per period the activity may use. -/
@[legal_model] def oldListings (c : Catalogue) (ps : List OldList) (entry : OldList → OldEntry) : List Listing :=
  ps.map (fun p => RuleGauge.Policy.listing c (entry p).listed (entry p).star)

/-- Recognised as a listed product: listed in at least one usable period. -/
@[legal_model] def oldRecognised (c : Catalogue) (ps : List OldList) (entry : OldList → OldEntry) : Bool :=
  (oldListings c ps entry).any (fun l => l != .unlisted)

theorem listing_listed (c : Catalogue) (l s : Bool) :
    (RuleGauge.Policy.listing c l s != .unlisted) = l := by
  cases c <;> cases l <;> cases s <;> rfl

theorem recognised_iff (c : Catalogue) (ps : List OldList) (e : OldList → OldEntry) :
    oldRecognised c ps e = true ↔ ∃ p ∈ ps, (e p).listed = true := by
  simp [oldRecognised, oldListings, listing_listed]

/-- A model on the 23rd energy list but dropped from the 24th: recognised in the
    未约定 window, not when the solicitation chose the 24th, nor for an activity started
    after 73号 was published. -/
theorem dropped_model :
    let e : OldList → OldEntry := fun p => if p = .energy23 then ⟨true, false⟩ else ⟨false, false⟩
    (match greenBasis .energy 20180801 20180820 none with
      | some (.lists ps) => oldRecognised .energy ps e | _ => false) = true ∧
    (match greenBasis .energy 20180801 20180820 (some .energy24) with
      | some (.lists ps) => oldRecognised .energy ps e | _ => true) = false ∧
    (match greenBasis .energy 20180901 20180920 none with
      | some (.lists ps) => oldRecognised .energy ps e | _ => true) = false := by decide

/-- ★ 品目 named in the text of 17号第一条 (23rd energy list). -/
@[legal_model] def starred23 : List String :=
  ["台式计算机", "便携式计算机", "平板式微型计算机", "激光打印机", "针式打印机", "液晶显示器",
   "制冷压缩机", "空调机组", "专用制冷、空调设备", "镇流器", "空调机", "电热水器",
   "普通照明用双端荧光灯", "电视设备", "视频设备", "便器", "水嘴"]

/-- ★ 品目 named in the text of 73号第一条 (24th energy list). -/
@[legal_model] def starred24 : List String :=
  ["台式计算机", "便携式计算机", "平板式微型计算机", "激光打印机", "针式打印机", "显示设备",
   "制冷压缩机", "空调机组", "专用制冷、空调设备", "镇流器", "空调机", "电热水器",
   "普通照明用双端荧光灯", "电视设备", "视频设备", "便器", "水嘴"]

/-- The two periods name 17 ★ 品目 each and differ in one: 液晶显示器 (23rd) became
    显示设备 (24th). Whether a given model falls in a ★ 品目 stays an input. -/
theorem starred_change :
    starred23.length = 17 ∧ starred24.length = 17 ∧
    starred24.filter (fun n => !starred23.contains n) = ["显示设备"] ∧
    starred23.filter (fun n => !starred24.contains n) = ["液晶显示器"] := by decide

end RuleGauge.Extern.Policy

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Extern.Policy

@[legal_model] def ruleCK2046002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 2, "条文"⟩,
      "本办法所称中小企业，是指在中华人民共和国境内依法设立，依据国务院批准的中小企业划分标准确定的中型企业、小型企业和微型企业，但与大企业的负责人为同一人，或者与大企业存在直接控股、管理关系的除外。符合中小企业划分标准的个体工商户，在政府采购活动中视同中小企业。"⟩
    methods := [.literal, .systematic]
    conclusion := "境内依法设立的中小微划型（300号十六类行业从业人员、营业收入、资产总额门槛及“或”“且”组合）与但书排除及个体工商户同等划型"
    scopeNote := "以采购条款为转引入口。外部规范的版本、期限和适用条件见对应定义旁的出处与限制。" }
  (
    @RuleGauge.Extern.Policy.Measure.unit,
    @RuleGauge.Extern.Policy.Indicators.get,
    @RuleGauge.Extern.Policy.reach,
    @RuleGauge.Extern.Policy.sizeStd,
    @RuleGauge.Extern.Policy.SizeStd.sme,
    @RuleGauge.Extern.Policy.SizeStd.mediumBand,
    @RuleGauge.Extern.Policy.SizeStd.smallBand,
    @RuleGauge.Extern.Policy.SizeStd.microBand,
    @RuleGauge.Extern.Policy.classify,
    @RuleGauge.Extern.Policy.sizeOf6,
    @RuleGauge.Extern.Policy.sizeRank,
    @RuleGauge.Extern.Policy.Indicators.le,
    @RuleGauge.Extern.Policy.Facts300.toSmeFacts,
    @RuleGauge.Extern.Policy.Facts300.toMarks,
    @RuleGauge.Extern.Policy.tierRank,
    @RuleGauge.Extern.Policy.worse)

@[legal_model] def ruleCK2046025 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 25, "条文"⟩,
      "本办法自2021年1月1日起施行。"⟩
    methods := [.literal, .systematic]
    conclusion := "2021-01-01施行并废止181号；46号与19号价格扣除幅度均无截止日；2012-01-01至2020-12-31公告项目按181号第五条6%-10%（应当）、第六条联合体2%-3%（“可给予”，接受联合体而不给联合体扣除也合法；46号第9条第二款改为“应当”）"
    scopeNote := "以采购条款为转引入口。外部规范的版本、期限和适用条件见对应定义旁的出处与限制。" }
  (
    @RuleGauge.Extern.Policy.regime,
    @RuleGauge.Extern.Policy.Part181.tier,
    @RuleGauge.Extern.Policy.Offer181.total,
    @RuleGauge.Extern.Policy.Offer181.smallShare,
    @RuleGauge.Extern.Policy.Offer181.allSmall,
    @RuleGauge.Extern.Policy.Offer181.partnerOK,
    @RuleGauge.Extern.Policy.channel181,
    @RuleGauge.Extern.Policy.band181,
    @RuleGauge.Extern.Policy.valid181,
    @RuleGauge.Extern.Policy.validAt)

@[legal_model] def ruleCK17141007 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck17141" "关于促进残疾人就业政府采购政策的通知", "2017-10-01", 7, "第七部分"⟩,
      "七、本通知自2017年10月1日起执行。"⟩
    methods := [.literal, .systematic]
    conclusion := "2017-10-01起残疾人福利性单位视同小微；2017-10-01至2020-12-31按181号幅度，2021年起按46号"
    scopeNote := "以采购条款为转引入口。外部规范的版本、期限和适用条件见对应定义旁的出处与限制。" }
  @RuleGauge.Extern.Policy.welfareOffer

@[legal_model] def ruleCK1909006 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck1909" "财政部发展改革委生态环境部市场监管总局关于调整优化节能产品、环境标志产品政府采购执行机制的通知", "2019-04-01", 6, "第六部分"⟩,
      "六、本通知自2019年4月1日起执行。"⟩
    methods := [.literal, .systematic]
    conclusion := "2019-04-01起按品目清单执行，财库〔2018〕70号、73号清单停止；此前按清单发布日与评审日选第二十一/二十二期环境标志、第二十三/二十四期节能清单，列入即认定（★为强制）"
    scopeNote := "以采购条款为转引入口。外部规范的版本、期限和适用条件见对应定义旁的出处与限制。" }
  (
    @RuleGauge.Extern.Policy.published,
    @RuleGauge.Extern.Policy.latestList,
    @RuleGauge.Extern.Policy.previousList,
    @RuleGauge.Extern.Policy.stopDate,
    @RuleGauge.Extern.Policy.greenBasis,
    @RuleGauge.Extern.Policy.greenBasisD,
    @RuleGauge.Extern.Policy.oldListings,
    @RuleGauge.Extern.Policy.oldRecognised,
    @RuleGauge.Extern.Policy.starred23,
    @RuleGauge.Extern.Policy.starred24)

end RuleGauge.Sources.Extern.Policy
