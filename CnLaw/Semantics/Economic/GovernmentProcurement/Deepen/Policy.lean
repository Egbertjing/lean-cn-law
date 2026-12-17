-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Formal.Policy
import CnLaw.Semantics.Economic.GovernmentProcurement.Contest.Calendar

/-!
Second-layer deepening of the `partial` rows of `data/government_procurement/coverage.csv`:
the computable parts of each clause that the earlier modules left as inputs or
did not touch. Official texts, read 2026-12-13:

* 财库〔2020〕46号 附件 PDF
  https://www.mof.gov.cn/gkml/caizhengwengao/wg2021/wg202101/202106/P020210604558958027276.pdf
* 财库〔2022〕19号 https://www.ccgp.gov.cn/zcfg/mof/202205/t20220531_17999872.htm
* 财库〔2014〕68号 https://www.ccgp.gov.cn/zcfg/mof/201406/t20140616_4619272.htm
* 财库〔2017〕141号 https://www.ccgp.gov.cn/zcfg/mof/201709/t20170904_8787205.htm
* 财库〔2019〕9号 https://www.ccgp.gov.cn/zcfg/mof/201902/t20190213_11628855.htm
* 财库〔2019〕19号 附件 http://gks.mof.gov.cn/ztztz/zhengfucaigouguanli/201904/P020190404409422168443.pdf
* 财库〔2019〕18号 附件 http://gks.mof.gov.cn/ztztz/zhengfucaigouguanli/201903/P020190329702478575295.pdf
* 国办发〔2025〕34号 https://www.mof.gov.cn/zhengwuxinxi/caizhengxinwen/202509/t20250930_3973725.htm
* 招标投标法第五十四条 (1999 text; the 2017 amendment did not touch 第五十四条)
  https://www.ndrc.gov.cn/xxgk/zcfb/qt/201511/t20151103_967422_ext.html

Facts (classification, truth, "合理", "原则上" departures, "能够满足判定需求")
stay Boolean inputs. Dates are yyyymmdd keys. Amounts in one integer unit.
-/
namespace RuleGauge.Deepen.Policy

open RuleGauge.Fulfil (Sector Size)
open RuleGauge.Policy
open RuleGauge.Formal.Policy

/-! ## 46号第2条: who is an SME -/

/-- 46号第2条. `domestic`: 在中华人民共和国境内依法设立. `size`: classification
    under the 国务院批准的划分标准 (external; the numbers are in another text).
    `sameHead`/`controlled`: the proviso (与大企业的负责人为同一人 / 直接控股、管理关系).
    `individual`: 第二款 个体工商户 meeting the standard, "视同中小企业". -/
@[legal_model] structure SmeFacts where
  domestic : Bool
  size : Size
  sameHead : Bool := false
  controlled : Bool := false
  individual : Bool := false
  deriving DecidableEq, Repr

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive SmeStatus where | notSME | medium | smallMicro
  deriving DecidableEq, Repr

/-- 46号第2条第一、二款. Individual businesses are classified exactly like enterprises. -/
@[legal_model] def smeStatus (f : SmeFacts) : SmeStatus :=
  if !f.domestic || f.sameHead || f.controlled then .notSME
  else match f.size with
    | .large => .notSME
    | .medium => .medium
    | .small | .micro => .smallMicro

/-- The proviso defeats every size, micro included. -/
theorem proviso_overrides_size (f : SmeFacts) (h : (f.sameHead || f.controlled) = true) :
    smeStatus f = .notSME := by
  obtain ⟨d, z, s, c, i⟩ := f
  cases d <;> cases s <;> cases c <;> simp_all [smeStatus]

/-- 第二款: being an individual business never changes the result. -/
theorem individual_same (f : SmeFacts) (b : Bool) :
    smeStatus { f with individual := b } = smeStatus f := rfl

/-- Agreement with the checklist `Fulfil.eligibleSize` (domestic, not large, no proviso). -/
theorem status_agrees_eligible (f : SmeFacts) :
    smeStatus f ≠ .notSME ↔ Fulfil.eligibleSize f.size f.domestic f.sameHead f.controlled = true := by
  obtain ⟨d, z, s, c, i⟩ := f
  cases d <;> cases s <;> cases c <;> cases z <;> simp [smeStatus, Fulfil.eligibleSize] <;> decide

/-- The faithful translation into `Policy.Marks`: the 境内依法设立 limb goes into
    `Marks.domestic`, the proviso into `excluded`. -/
@[legal_model] def SmeFacts.toMarks (f : SmeFacts) : Marks :=
  { size := f.size, domestic := f.domestic, excluded := f.sameHead || f.controlled }

theorem toMarks_smallMicro (f : SmeFacts) :
    (f.toMarks).smallMicro = true ↔ smeStatus f = .smallMicro := by
  obtain ⟨d, z, s, c, i⟩ := f
  cases d <;> cases s <;> cases c <;> cases z <;>
    simp [smeStatus, SmeFacts.toMarks, Marks.smallMicro, Fulfil.smallOrMicro]

/-- 旧版已修正，现与 `smeStatus` 一致：`Policy.Marks.smallMicro` now carries the
    境内依法设立 limb, so on every `Marks` it agrees with 第2条 as computed by
    `smeStatus` (the proviso read from `excluded`). A small firm set up abroad is
    not small/micro on either side. -/
theorem marks_ignore_domestic (m : Marks) :
    m.smallMicro = true ↔
      smeStatus { domestic := m.domestic, size := m.size, sameHead := m.excluded } = .smallMicro := by
  obtain ⟨z, x, p, w, d⟩ := m
  cases z <;> cases x <;> cases d <;> simp [smeStatus, Marks.smallMicro, Fulfil.smallOrMicro]

/-! ## 46号第4条: item test, 第二款 mixed goods, 第三款 consortia; 第11条 declaration -/

/-- 46号附1 (both forms): "全部由符合政策要求的中小企业制造 / 承建 / 承接". Every
    part is SME-supplied under the 第4条 item test (medium included). This is the
    project's word-by-word reading of "全部" over the WHOLE offer, used for the
    reserved lot (第4条第二款). It is not the 第11条 test for the price channels:
    附1 itself lists "联合体中的中小企业、签订分包意向协议的中小企业", i.e. the form
    is drafted for the SME side of a consortium or subcontract (see
    `partner_ignores_form_wording`). -/
@[legal_model] def formDeclarable (o : Offer) : Bool :=
  !o.parts.isEmpty && o.parts.all (fun i => i.tier != .large)

/-- Admission to a lot reserved for SMEs (第7条, 第8条（一）): SME supply of every
    part (第4条第一、二款) and the 第11条 declaration ("否则不得享受"). -/
@[legal_model] def reservedAdmits (o : Offer) : Bool := o.declared && formDeclarable o

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive JointStatus where | notSME | sme | smallMicro
  deriving DecidableEq, Repr

/-- 第4条第三款: a consortium whose members are all SMEs is an SME; all small/micro,
    a small/micro enterprise. Applied to solo offers too (one part). -/
@[legal_model] def jointStatus (o : Offer) : JointStatus :=
  if !formDeclarable o then .notSME else if o.allSmall then .smallMicro else .sme

/-- 第4条第二款 (and the 附1 "全部"): one large-supplied part closes the reserved lot. -/
theorem large_part_bars (o : Offer) (i : Item) (hi : i ∈ o.parts) (hl : i.tier = .large) :
    reservedAdmits o = false ∧ jointStatus o = .notSME := by
  have hf : formDeclarable o = false := by
    have : o.parts.all (fun i => i.tier != .large) = false :=
      List.all_eq_false.mpr ⟨i, hi, by simp [hl]⟩
    simp [formDeclarable, this]
  simp [reservedAdmits, jointStatus, hf]

theorem joint_smallMicro_iff (o : Offer) : jointStatus o = .smallMicro ↔ o.allSmall = true := by
  unfold jointStatus
  cases hf : formDeclarable o <;> cases ha : o.allSmall <;> simp
  -- allSmall but not declarable is impossible
  simp only [Offer.allSmall, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ha
  simp only [formDeclarable, Bool.and_eq_false_iff, List.all_eq_false] at hf
  rcases hf with h | ⟨i, hi, hne⟩
  · exact absurd ha.1 (by simpa using h)
  · simp [ha.2 i hi] at hne

/-- A medium manufacturer is an SME: admitted to a reserved lot, but 第9条 gives it no
    price channel (only small/micro supply). -/
theorem medium_reserved_no_deduction :
    let o : Offer := { form := .solo, parts := [{ maker := { size := .medium } }], declared := true }
    reservedAdmits o = true ∧ jointStatus o = .sme ∧ channel o = .none := by decide

/-- 第11条: without the declaration, neither the reserved lot nor a price channel. -/
theorem undeclared_loses_both (o : Offer) (h : o.declared = false) :
    reservedAdmits o = false ∧ channel o = .none :=
  ⟨by simp [reservedAdmits, h], undeclared_none o h⟩

/-- No conflict (旧名 `form_partner_tension`，review3 r4 问题3 撤回): 第11条 asks only
    that the declaration be filed (`declared`), and 附1 is drafted for "联合体中的
    中小企业、签订分包意向协议的中小企业", so the small/micro member declares its own
    share. Proved here: the partner channel needs exactly the filed declaration and
    the 第9条第二款 tests; `formDeclarable` (the word-by-word "全部" reading over the
    whole offer) is not among its conditions, and a large+small consortium that
    fails that reading still reaches it (`partner_form_example`). -/
theorem partner_ignores_form_wording (o : Offer) :
    channel o = .partner ↔ o.declared = true ∧ o.partnerOK = true := by
  have ex := full_partner_exclusive o
  unfold channel
  cases hd : o.declared <;> cases ha : o.allSmall <;> cases hp : o.partnerOK <;>
    simp_all

/-- Example for `partner_ignores_form_wording`: the large+small goods consortium gets
    the partner channel although the whole-offer "全部" reading fails. -/
theorem partner_form_example :
    let o : Offer :=
      { form := .joint, declared := true, accepted := true, agreement := true,
        parts := [{ maker := { size := .large }, amount := 60 },
        { maker := { size := .small }, amount := 40 }] }
    channel o = .partner ∧ formDeclarable o = false := by decide

/-! ## 46号第6条: the issuer of a 第（五）项 case; budget listing -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive RuleLevel where | central | provincial | city | county
  deriving DecidableEq, Repr

@[legal_model] def RuleLevel.provincialOrAbove : RuleLevel → Bool
  | .central | .provincial => true
  | _ => false

/-- 第6条第二款 with (五) "省级以上人民政府财政部门规定的其他情形" checked for the
    issuer's level; (一)至(四) facts stay external. -/
@[legal_model] def exceptedBy (f : ReserveFacts) (fifthIssuer : Option RuleLevel) : Bool :=
  f.nonEnterprise || f.irreplaceable || f.supplyRisk || f.framework ||
    (f.provincial && fifthIssuer.any RuleLevel.provincialOrAbove)

theorem exceptedBy_implies (f : ReserveFacts) (l : Option RuleLevel)
    (h : exceptedBy f l = true) : f.excepted = true := by
  obtain ⟨a, b, c, d, e⟩ := f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
    simp_all [exceptedBy, ReserveFacts.excepted, Fulfil.reservationException]

/-- A city finance bureau's rule is not a (五) case; the project stays reserved. -/
theorem city_rule_not_exception :
    exceptedBy { provincial := true } (some .city) = false ∧
    exceptedBy { provincial := true } (some .provincial) = true ∧
    ({ provincial := true } : ReserveFacts).excepted = true ∧
    Fulfil.classifyReserve .goods 1000000 150000000 20250101
      (exceptedBy { provincial := true } (some .city)) false false = .exclusive := by decide

/-- 第6条第一款, duty of the 主管预算单位: every reserved share is listed separately
    in the government procurement budget. -/
@[legal_model] structure PlanLine where
  reserved : Nat
  listedSeparately : Bool
  deriving DecidableEq, Repr

@[legal_model] def art6BudgetOK (ls : List PlanLine) : Bool :=
  ls.all (fun l => l.reserved == 0 || l.listedSeparately)

theorem unlisted_reserve_fails (ls : List PlanLine) (l : PlanLine) (h : l ∈ ls)
    (hr : 0 < l.reserved) (hl : l.listedSeparately = false) : art6BudgetOK ls = false := by
  apply List.all_eq_false.mpr
  refine ⟨l, h, ?_⟩
  have : (l.reserved == 0) = false := by simp; omega
  simp [this, hl]

/-! ## 46号第7条: the exclusive window, in general -/

/-- From the purchase threshold (inclusive, "以上") to 200万 / 400万 (inclusive, "以下"). -/
theorem exclusive_window (s : Sector) (t b d : Nat) (ht : t ≤ b)
    (hb : b ≤ Fulfil.exclusiveCapFen s) (hd : 20210101 ≤ d) (tl : Bool) :
    Fulfil.classifyReserve s t b d false false tl = .exclusive := by
  have h1 : ¬ d < 20210101 := by omega
  have h2 : ¬ b < t := by omega
  simp [Fulfil.classifyReserve, h1, h2, hb]

theorem above_cap_not_exclusive (s : Sector) (t b d : Nat) (hb : Fulfil.exclusiveCapFen s < b)
    (e l tl : Bool) : Fulfil.classifyReserve s t b d e l tl ≠ .exclusive := by
  have hc : ¬ b ≤ Fulfil.exclusiveCapFen s := by omega
  unfold Fulfil.classifyReserve
  split
  · simp
  split
  · simp
  split
  · simp
  try simp only [hc, ite_false]
  cases s <;> simp only <;> (try split) <;> simp

/-- A local threshold above the cap leaves no exclusive window at all. -/
theorem no_window_above_cap (s : Sector) (t d : Nat) (ht : Fulfil.exclusiveCapFen s < t)
    (b : Nat) (e l tl : Bool) : Fulfil.classifyReserve s t b d e l tl ≠ .exclusive := by
  by_cases hb : b < t
  · by_cases hc : (l || decide (d < 20210101)) = true
    · simp [Fulfil.classifyReserve, hc]
    · simp only [Fulfil.classifyReserve, hc, ite_false, Bool.false_eq_true, hb, ite_true]
      simp
  · exact above_cap_not_exclusive s t b d (by omega) e l tl

/-! ## 46号第8条: counting the reserved share -/

/-- 第8条（一）whole project / reserved lot; （二）required consortium with the SME part
    at `pct`%; （三）required subcontract of `pct`%. -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Way where | whole | lot | joint (pct : Nat) | sub (pct : Nat)
  deriving DecidableEq, Repr

@[legal_model] def Way.pct : Way → Nat
  | .whole | .lot => 100
  | .joint p | .sub p => min p 100

/-- `related`: 第8条第二款 control/management relation on the SME side. -/
@[legal_model] structure ReserveLine where
  way : Way
  budget : Nat
  related : Bool := false
  deriving DecidableEq, Repr

/-- Reserved amount × 100. A consortium or subcontract measure counts only the SME
    part (附2 asks for "预留给中小企业的比例"); a related SME counts nothing. -/
@[legal_model] def ReserveLine.scaled (l : ReserveLine) : Nat := if l.related then 0 else l.way.pct * l.budget

/-- 第8条 base: "超过200万元的货物和服务…超过400万元的工程…中适宜由中小企业提供的"
    projects (sector, budget, suitable). -/
@[legal_model] def art8Base (ps : List (Sector × Nat × Bool)) : Nat :=
  ((ps.filter (fun p => p.2.2 && decide (Fulfil.exclusiveCapFen p.1 < p.2.1))).map (·.2.1)).sum

/-- 30% (or the period's floor) of the base, 60% of the reserved part for small/micro.
    `microScaled` is the small/micro amount × 100. -/
@[legal_model] def art8OK (base : Nat) (ls : List ReserveLine) (microScaled : Nat) (floorPct : Nat := 30) : Bool :=
  let r := (ls.map ReserveLine.scaled).sum
  decide (0 < base ∧ floorPct * base ≤ r ∧ microScaled ≤ r ∧ 60 * r ≤ 100 * microScaled)

/-- A 200万 goods project is a 第7条 project, outside the 第8条 base; one fen more is in. -/
theorem base_excludes_art7 :
    art8Base [(.goods, 200000000, true)] = 0 ∧
    art8Base [(.goods, 200000001, true)] = 200000001 ∧
    art8Base [(.works, 400000000, true), (.services, 300000000, false)] = 0 := by decide

/-- A required consortium counts its SME share only: 30% of the whole base passes,
    20% fails, although the whole budget is "involved" in both. -/
theorem joint_counts_share :
    art8OK 1000 [{ way := .joint 30, budget := 1000 }] 18000 = true ∧
    art8OK 1000 [{ way := .joint 20, budget := 1000 }] 12000 = false ∧
    art8OK 1000 [{ way := .joint 100, budget := 1000, related := true }] 0 = false := by decide

theorem related_counts_nothing (l : ReserveLine) (h : l.related = true) : l.scaled = 0 := by
  simp [ReserveLine.scaled, h]

/-- 30% × 60%: small/micro get at least 18% of the base. -/
theorem art8_micro_18 (b m : Nat) (ls : List ReserveLine) (h : art8OK b ls m = true) :
    18 * b ≤ m := by
  simp only [art8OK, decide_eq_true_eq] at h
  omega

/-! ## 46号第9条: the engineering price-points variant -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive WorksVariant where | deduction | points
  deriving DecidableEq, Repr

/-- 第9条第一、二款: 招标投标法 works evaluated by 综合评估法 without the 低价优先法
    get price POINTS (原报价 scored, then +r% of the price score); every other
    works case gets the price deduction. -/
@[legal_model] def worksVariant (tenderLaw comprehensive lowPriceFirst : Bool) : WorksVariant :=
  if tenderLaw && comprehensive && !lowPriceFirst then .points else .deduction

@[legal_model] def lowest (xs : List Nat) (d : Nat) : Nat := xs.foldl min d

/-- Price score × 10000 under the 低价优先 formula (full × benchmark / price) for a
    bid `q = (quote, bp)` among `bids`. Deduction: benchmark and own price are
    evaluation prices. Points: benchmark and own price are original quotes; the
    own score is then raised by bp. -/
@[legal_model] def worksScore (v : WorksVariant) (full : Nat) (bids : List (Nat × Nat)) (q : Nat × Nat) : Nat :=
  match v with
  | .deduction =>
    let ev := fun (x : Nat × Nat) => x.1 * (10000 - x.2)
    full * 10000 * lowest (bids.map ev) (ev q) / ev q
  | .points => full * lowest (bids.map Prod.fst) q.1 * (10000 + q.2) / q.1

/-- Points do not move anyone else: a bidder without a rate keeps its score
    whatever rates the others receive. -/
theorem points_rivals_unaffected (full : Nat) (bids : List (Nat × Nat)) (q : Nat × Nat)
    (g : Nat × Nat → Nat) :
    worksScore .points full (bids.map (fun x => (x.1, g x))) q = worksScore .points full bids q := by
  simp [worksScore, Function.comp_def]

/-- A deduction does move rivals: a 10% deduction for the 110 bid lowers the 100
    bidder's score from 30 to 29.7 (×10000). -/
theorem deduction_moves_rivals :
    worksScore .deduction 30 [(100, 0), (110, 0)] (100, 0) = 300000 ∧
    worksScore .deduction 30 [(100, 0), (110, 1000)] (100, 0) = 297000 ∧
    worksScore .points 30 [(100, 0), (110, 1000)] (100, 0) = 300000 := by decide

/-- Gap: 第9条 sets no ceiling, so the lowest bidder with 5% points scores 31.5 out
    of a 30-point price item. -/
theorem points_can_exceed_full :
    worksScore .points 30 [(100, 500), (110, 0)] (100, 500) = 315000 ∧ 30 * 10000 < 315000 := by
  decide

theorem variant_cases :
    worksVariant true true false = .points ∧ worksVariant true true true = .deduction ∧
    worksVariant true false false = .deduction ∧ worksVariant false true false = .deduction := by
  decide

/-! ## 46号第10条: after suspension the lot is non-reserved -/

@[legal_model] def reservedAfterInvite (reserved publiclyInvited : Bool) (qs : List Nat) : Bool :=
  reserved && !Fulfil.restartRequired reserved publiclyInvited qs

theorem nonreserved_has_range (s : Sector) (d : Nat) (hd : 20210101 ≤ d) (p w : Bool) :
    Fulfil.benefitRange s d false true p w ≠ .unavailable := by
  have h : ¬ d < 20210101 := by omega
  simp only [Fulfil.benefitRange, h, ite_false, Bool.false_or, Bool.not_true, Bool.false_eq_true]
  cases s <;> simp only <;> (try split) <;> (try split) <;> simp

/-- 第10条: fewer than 3 qualified SMEs after a public notice → the lot is re-run as
    non-reserved, which opens the 第9条 price channel that the reserved lot lacked. -/
theorem restart_opens_deduction (s : Sector) (d : Nat) (hd : 20210101 ≤ d) (qs : List Nat)
    (h : Fulfil.restartRequired true true qs = true) (p w : Bool) :
    Fulfil.benefitRange s d (reservedAfterInvite true true qs) true p w ≠ .unavailable ∧
    Fulfil.benefitRange s d true true p w = .unavailable := by
  have e : reservedAfterInvite true true qs = false := by simp [reservedAfterInvite, h]
  rw [e]
  exact ⟨nonreserved_has_range s d hd p w, Fulfil.reserved_has_no_price_channel s d hd true p w⟩

/-- Gap: 第10条 only covers lots that invited suppliers "通过发布公告方式". A reserved
    lot reached by other invitation with one SME is not suspended by the text. -/
theorem uninvited_silent :
    reservedAfterInvite true true [1, 2, 3] = true ∧
    reservedAfterInvite true true [1, 1] = false ∧
    reservedAfterInvite true false [1] = true := by decide

/-! ## 46号第12条: what the solicitation must state -/

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive LotKind where | reservedLot | reservedByJointOrSub | nonReserved
  deriving DecidableEq, Repr

/-- 第12条（一）（二）（三）（四）（六）. (五) depends on "采购人认为具备相关条件"
    (judgment) and (七) on other rules; neither is here. -/
@[legal_model] structure SmeDocItems where
  exclusiveStated : Bool := false
  subjectAndBudget : Bool := false
  shareRatio : Option Nat := none
  ratioIsQualification : Bool := false
  rate : Option Schedule := none
  noUpwardSub : Bool := false
  industry : Bool := false
  deriving DecidableEq, Repr

@[legal_model] def art12OK (k : LotKind) (s : Sector) (announced : Nat) (d : SmeDocItems) : Bool :=
  d.noUpwardSub && d.industry &&
  match k with
  | .reservedLot => d.exclusiveStated && d.subjectAndBudget
  | .reservedByJointOrSub =>
    d.ratioIsQualification && d.shareRatio.any (fun r => decide (0 < r ∧ r ≤ 100))
  | .nonReserved => d.rate.any (fun sc => sc.valid s announced)

theorem industry_always (k : LotKind) (s : Sector) (a : Nat) (d : SmeDocItems)
    (h : d.industry = false) : art12OK k s a d = false := by
  simp [art12OK, h]

/-- A non-reserved lot needs a rate lawful on its announcement date: none, or a stale
    8% goods rate after 2022-07-01, fails (19号第二部分). -/
theorem nonreserved_rate_needed :
    let base : SmeDocItems := { noUpwardSub := true, industry := true }
    art12OK .nonReserved .goods 20250101 base = false ∧
    art12OK .nonReserved .goods 20250101 { base with rate := some { full := 800 } } = false ∧
    art12OK .nonReserved .goods 20250101 { base with rate := some { full := 1000 } } = true := by
  decide

/-- Gap: 第8条（二）（三）and 第12条（二）require "一定比例" with no floor (unlike the
    30% of 第9条第二款). A 1% ratio is a lawful document, but counts 1% in 第8条. -/
theorem measure_ratio_no_floor :
    art12OK .reservedByJointOrSub .works 20250101
      { noUpwardSub := true, industry := true, shareRatio := some 1, ratioIsQualification := true }
      = true ∧
    art8OK 1000 [{ way := .joint 1, budget := 1000 }] 600 = false := by decide

/-! ## 46号第16条: the 10-working-day reply on a holiday calendar -/

/-- 第16条第二款: 10 working days after receipt, on a verified calendar
    (`Contest.Calendar`, working-day flags by day index); `none` when the calendar
    is too short. -/
@[legal_model] def assessmentDue (cal : Contest.Calendar) (received : Nat) : Option Nat :=
  (Contest.available cal received [] false)[9]?

@[legal_model] def assessmentOnTime (cal : Contest.Calendar) (received replied : Nat) : Option Bool :=
  (assessmentDue cal received).map (fun d => decide (received ≤ replied ∧ replied ≤ d))

theorem due_is_working_day (cal : Contest.Calendar) (r d : Nat) (h : assessmentDue cal r = some d) :
    r < d ∧ d < cal.length ∧ cal[d]?.getD false = true := by
  have hm := List.mem_of_getElem? h
  obtain ⟨a, b, c, _⟩ := (Contest.available_iff ..).mp hm
  exact ⟨b, a, c⟩

/-- A 7-day holiday right after receipt moves the deadline from day 10 to day 17;
    a reply on calendar day 15 is in time, which the bare index check would refuse. -/
theorem holiday_extends :
    assessmentDue (List.replicate 30 true) 0 = some 10 ∧
    assessmentDue ([true] ++ List.replicate 7 false ++ List.replicate 22 true) 0 = some 17 ∧
    assessmentOnTime ([true] ++ List.replicate 7 false ++ List.replicate 22 true) 0 15 = some true ∧
    Fulfil.onTime 0 15 10 = false := by decide

/-! ## 46号第18条: yearly report and explanation -/

/-- 第18条: from 2022 the 主管预算单位 reports the PREVIOUS year to the same-level
    finance department and publishes 附2 on ccgp.gov.cn; a shortfall against "本办法
    规定的预留份额比例" (30% / 60%) needs an explanation. -/
@[legal_model] structure ExecReport where
  reportYear : Nat
  coveredYear : Nat
  toSameLevelFinance : Bool
  publishedOnCcgp : Bool
  suitable : Nat
  reserved : Nat
  micro : Nat
  explained : Bool
  deriving DecidableEq, Repr

@[legal_model] def execReportOK (r : ExecReport) : Bool :=
  decide (r.reportYear < 2022) ||
    (r.coveredYear + 1 == r.reportYear && r.toSameLevelFinance && r.publishedOnCcgp &&
      (Fulfil.reserveOK r.suitable r.reserved r.micro 30 || r.explained))

theorem shortfall_needs_explanation (r : ExecReport) (hy : 2022 ≤ r.reportYear)
    (hc : r.coveredYear + 1 = r.reportYear) (hf : r.toSameLevelFinance = true)
    (hp : r.publishedOnCcgp = true)
    (hs : Fulfil.reserveOK r.suitable r.reserved r.micro 30 = false) :
    execReportOK r = r.explained := by
  have : ¬ r.reportYear < 2022 := by omega
  simp [execReportOK, this, hc, hf, hp, hs]

/-- 第18条 measures the explanation duty against "本办法规定的预留份额比例", i.e. 46号's
    own 30%; 19号 raised the works reservation but did not amend 第18条. Works
    reserved at 35% in 2022H2 missed 19号's 40% yet need no explanation. This is the
    default reading (律师清单第98条, `execReportOK19` default `.text46`). -/
theorem forty_shortfall_unexplained :
    Fulfil.reserveOK 1000 350 210 40 = false ∧
    execReportOK ⟨2023, 2022, true, true, 1000, 350, 210, false⟩ = true ∧
    execReportOK ⟨2023, 2021, true, true, 1000, 350, 210, false⟩ = false := by decide

/-- 第18条"未达到本办法规定的预留份额比例"用哪个比例衡量。 -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Floor18 where
  /-- 另一读法：财库〔2022〕19号第三条把超过400万元工程的预留份额"由30%以上阶段性提高至40%以上"
      （其后延续，见 `Fulfil.worksFloor`），提高了的那些工程按40%衡量。 -/
  | raisedBy19
  /-- 默认：只认46号本身写的30%（`execReportOK`）。第18条写"本办法规定的"，19号没有修改第18条。 -/
  | text46
  deriving DecidableEq, Repr

/-- `raised40`：报送的数字属于预留比例被提高到40%的工程（2022年下半年起至2023年底的超过400万元
    工程，2024-06-29起适用招标投标法的此类工程；即 `Fulfil.worksFloor` 给40%的项目，外部认定）。 -/
@[legal_model] def execReportFloor (raised40 : Bool) (r : Floor18 := .text46) : Nat :=
  if raised40 && r == .raisedBy19 then 40 else 30

-- 建议口径（律师清单第98条，待律师确认）：按46号第18条文义"本办法规定的预留份额比例"即30%衡量是否须说明，19号提高预留比例但未改第18条，不增设说明义务；另一读法：`r := .raisedBy19`（凡40%期间的工程都按40%衡量，2022年下半年与2023年同样处理）
/-- 第18条带比例口径的版本。`raised40` 见 `execReportFloor`。默认 `.text46` 时与 `execReportOK`
    完全相同（`execReportOK19_default`）。
    已修正（review3 r7 第7点）：原默认按19号40%衡量、且只对"2022年下半年"生效，2023年按40%
    预留的工程却按30%衡量，前后不一；现默认回到第18条文义30%，另一读法对所有40%期间一致适用。 -/
@[legal_model] def execReportOK19 (rep : ExecReport) (raised40 : Bool) (r : Floor18 := .text46) : Bool :=
  decide (rep.reportYear < 2022) ||
    (rep.coveredYear + 1 == rep.reportYear && rep.toSameLevelFinance && rep.publishedOnCcgp &&
      (Fulfil.reserveOK rep.suitable rep.reserved rep.micro (execReportFloor raised40 r) ||
        rep.explained))

/-- 不在19号范围内时与 `execReportOK` 完全一致，口径参数不起作用。 -/
theorem execReportOK19_outside (rep : ExecReport) (r : Floor18) :
    execReportOK19 rep false r = execReportOK rep := by
  simp [execReportOK19, execReportOK, execReportFloor]

/-- 只认46号30%的口径，在任何数字上都与 `execReportOK` 相同。 -/
theorem execReportOK19_text46 (rep : ExecReport) (w : Bool) :
    execReportOK19 rep w .text46 = execReportOK rep := by
  cases w <;> simp [execReportOK19, execReportOK, execReportFloor]

/-- 默认口径就是第18条文义：不带口径参数时，任何报告、任何期间都按30%衡量。 -/
theorem execReportOK19_default (rep : ExecReport) (w : Bool) :
    execReportOK19 rep w = execReportOK rep := execReportOK19_text46 rep w

/-- 反向检验（review3 r7 第7点）：2023年度超过400万元的工程预留35%、未说明。修前默认只看
    "2022年下半年"标记，2023年按30%判合格而2022年下半年判不合格；现默认两年都按30%判合格，
    切到 `.raisedBy19` 两年都按40%判不合格。 -/
theorem floor18_years_consistent :
    execReportOK19 ⟨2024, 2023, true, true, 1000, 350, 210, false⟩ true = true ∧
    execReportOK19 ⟨2023, 2022, true, true, 1000, 350, 210, false⟩ true = true ∧
    execReportOK19 ⟨2024, 2023, true, true, 1000, 350, 210, false⟩ true .raisedBy19 = false ∧
    execReportOK19 ⟨2023, 2022, true, true, 1000, 350, 210, false⟩ true .raisedBy19 = false := by
  decide

/-! ## 46号第19条: the composite verdict -/

/-- 第19条 on the facts: `none` only when the reservation rule is unresolved
    (`checkVersion`) and the deduction limb is not breached. The deduction limb
    covers 价格分加分 too: `applied` is the rate in bp used for points or deduction. -/
@[legal_model] def art19Outcome (role : Contest.Office) (r : Fulfil.Reservation) (exclusiveDone : Bool)
    (suitable reserved micro : Nat) (sc : Schedule) (ch : Channel) (applied gain : Nat)
    (serious suspected : Bool) : Option (Option Contest.OfficeEffect) :=
  let ded := deductionMissed sc ch applied
  match reservationMissed r exclusiveDone suitable reserved micro with
  | some res => some (art19Effect role res ded gain serious suspected)
  | none => if ded then some (art19Effect role false true gain serious suspected) else none

theorem deduction_breach_decides (role : Contest.Office) (r : Fulfil.Reservation) (x : Bool)
    (s v m : Nat) (sc : Schedule) (ch : Channel) (a g : Nat) (se su : Bool)
    (h : deductionMissed sc ch a = true) :
    ∃ e, art19Outcome role r x s v m sc ch a g se su = some (some e) ∧ e.disciplineAndNotify = true := by
  have key : ∀ res, ((res && role == .buyer) || true) = true := by intro res; simp
  unfold art19Outcome
  cases hr : reservationMissed r x s v m <;>
    simp [h, art19Effect, key, Contest.officeEffect, Contest.source]

/-- Works points at 4% under a 4% schedule are right; 3% is a 第19条 breach. -/
theorem points_limb :
    deductionMissed { full := 400 } .full 300 = true ∧
    deductionMissed { full := 400 } .full 400 = false ∧
    Schedule.valid { full := 400 } .works 20250101 = true := by decide

/-! ## 46号第20条第二款: 招标投标法第五十四条 -/

/-- 招标投标法第五十四条. 第一款: 中标无效, damages if loss, criminal liability.
    第二款 (依法必须进行招标的项目, not a crime): 5‰–10‰ of the award amount,
    5%–10% of that on the responsible persons, confiscation of gains; 情节严重:
    1–3 years' exclusion from must-tender projects with notice, up to licence revocation. -/
@[legal_model] structure TL54Effect where
  awardVoid : Bool
  damages : Bool
  criminal : Bool
  fine : Contest.Rate
  staffFine : Bool
  confiscate : Bool
  exclusion : Option Contest.Band
  licenceRevocable : Bool
  deriving DecidableEq, Repr

@[legal_model] def tl54 (mustTender loss crime serious : Bool) (gain : Nat) : TL54Effect :=
  let admin := mustTender && !crime
  ⟨true, loss, crime, if admin then .fiveToTen else .noFineHere, admin, admin && decide (0 < gain),
    if admin && serious then some Contest.exclusionYears else none, admin && serious⟩

/-- 46号第20条 both paragraphs: GPL 77 route, or the 招标投标法 route for its works. -/
@[legal_model] def art20Effect (tenderWorks untrue mustTender loss serious crime : Bool) (gain : Nat) :
    Option (Contest.SupplierEffect ⊕ TL54Effect) :=
  if !untrue then none
  else if tenderWorks then some (.inr (tl54 mustTender loss crime serious gain))
  else some (.inl (Contest.supplier [.falseBid true] {} gain serious crime))

/-- The same untrue declaration is treated more lightly on the works route: no
    exclusion unless serious, no fine for a project that need not be tendered or
    when a crime is found; GPL 77 always gives the fine band and 1–3 years. -/
theorem tender_route_lighter (g : Nat) (l c : Bool) :
    (∃ e, art20Effect false true false l false c g = some (.inl e) ∧
      e.exclusion = some Contest.exclusionYears ∧ e.fine = .fiveToTen ∧ e.invalid = true) ∧
    (tl54 true l false false g).exclusion = none ∧
    (tl54 false l false true g).fine = .noFineHere ∧
    (tl54 true l true true g).fine = .noFineHere ∧
    (tl54 true l c true g).awardVoid = true := by
  refine ⟨⟨_, rfl, ?_⟩, by simp [tl54], by simp [tl54], by simp [tl54], rfl⟩
  simp [Contest.supplier, Contest.attractsBand, Contest.directInvalid, Contest.failedNotice]

theorem art20Effect_routes (g : Nat) (m l s c : Bool) :
    art20Effect true true m l s c g = some (.inr (tl54 m l c s g)) ∧
    art20Effect false false m l s c g = none ∧ art20Effect true false m l s c g = none := by
  simp [art20Effect]

/-! ## 46号第22条: no duty of the 办法 reaches an excluded project -/

@[legal_model] def in46 (foreignAid special : Bool) : Bool := !(foreignAid || special)

@[legal_model] def scopedPublicationOK (fa sp tw rl : Bool) (ch : Channel) (r c : Nat) (p : Option Nat) : Bool :=
  !in46 fa sp || smePublicationOK tw rl ch r c p

@[legal_model] def scopedArt14 (fa sp : Bool) (m : Measure) (marked attached : Bool) : Bool :=
  !in46 fa sp || art14OK m marked attached

@[legal_model] def scopedArt19 (fa sp : Bool) (role : Contest.Office) (res ded : Bool) (g : Nat) (s c : Bool) :
    Option Contest.OfficeEffect :=
  if in46 fa sp then art19Effect role res ded g s c else none

theorem excluded_duties_off (fa sp : Bool) (h : (fa || sp) = true) (tw rl : Bool) (ch : Channel)
    (r c : Nat) (p : Option Nat) (m : Measure) (mk at_ : Bool) (role : Contest.Office)
    (res ded : Bool) (g : Nat) (s k : Bool) :
    scopedPublicationOK fa sp tw rl ch r c p = true ∧ scopedArt14 fa sp m mk at_ = true ∧
    scopedArt19 fa sp role res ded g s k = none := by
  simp [scopedPublicationOK, scopedArt14, scopedArt19, in46, h]

theorem included_unchanged (tw rl : Bool) (ch : Channel) (r c : Nat) (p : Option Nat) (m : Measure)
    (mk at_ : Bool) (role : Contest.Office) (res ded : Bool) (g : Nat) (s k : Bool) :
    scopedPublicationOK false false tw rl ch r c p = smePublicationOK tw rl ch r c p ∧
    scopedArt14 false false m mk at_ = art14OK m mk at_ ∧
    scopedArt19 false false role res ded g s k = art19Effect role res ded g s k := by
  simp [scopedPublicationOK, scopedArt14, scopedArt19, in46]

/-! ## 19号第三部分: the provincial report -/

/-- 19号第三部分末句: 省级财政部门 report "于2022年6月30日前" (read inclusive). -/
@[legal_model] def provincialReport19OK (reported : Option Nat) : Bool := reported.any (· ≤ 20220630)

theorem report_before_execution (d : Nat) (h : provincialReport19OK (some d) = true) :
    d < 20220701 ∧ provincialReport19OK none = false := by
  simp [provincialReport19OK] at h
  exact ⟨by omega, rfl⟩

/-! ## 68号第二、三条, 141号第三条: deemed small/micro in reservations -/

/-- Small/micro part of awarded amounts (the 60% numerator of 46号第8条). -/
@[legal_model] def microAmount (cs : List (Marks × Nat)) : Nat :=
  ((cs.filter (fun c => c.1.tier == .smallMicro)).map (·.2)).sum

theorem deemed_micro (m : Marks) (h : (m.prison || m.welfare) = true) (a : Nat) :
    microAmount [(m, a)] = a := by
  have : m.deemed = true := by
    simp only [Marks.deemed, Bool.or_eq_true] at h ⊢
    rcases h with h | h <;> simp [h]
  simp [microAmount, Marks.tier, this]

/-- 68号第二条 "享受预留份额": a large-sized prison enterprise and a welfare unit
    are admitted to a reserved lot as small/micro suppliers. -/
theorem deemed_admitted_reserved :
    let p : Offer := { form := .solo, declared := true,
                       parts := [{ maker := { size := .large, prison := true } }] }
    let w : Offer := { form := .solo, declared := true,
                       parts := [{ maker := { size := .medium, welfare := true } }] }
    reservedAdmits p = true ∧ jointStatus p = .smallMicro ∧
    reservedAdmits w = true ∧ jointStatus w = .smallMicro := by decide

/-- 68号第三条 meets 46号第8条 on the same base: a uniform budget 30% reserved for
    prison enterprises (all small/micro) satisfies both the 30% and the 60% test. -/
theorem uniform_meets_46 (u r : Nat) (hu : 0 < u) (h : uniformReserveOK u r = true) :
    Fulfil.reserveOK u r r 30 = true := by
  simp only [uniformReserveOK, decide_eq_true_eq] at h
  simp [Fulfil.reserveOK]
  omega

/-! ## 141号第一条: welfare unit from its staff records -/

/-- 141号第一条第二款: 《中华人民共和国残疾人证》 or 《残疾军人证（1至8级）》. -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Card where | disability | veteran (grade : Nat) | noCard
  deriving DecidableEq, Repr

@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Insurance where | pension | medical | unemployment | injury | maternity
  deriving DecidableEq, Repr

@[legal_model] def allInsurances : List Insurance := [.pension, .medical, .unemployment, .injury, .maternity]

/-- One person. `workingAge`: 法定劳动年龄内 (external; retirement ages are set
    elsewhere). `employed`: 建立劳动关系并依法签订劳动合同或者服务协议 (the 在职职工
    of 第二款). `monthlyWages`: paid wages, one per month. -/
@[legal_model] structure Worker where
  card : Card := .noCard
  workingAge : Bool := true
  employed : Bool := true
  contractMonths : Nat := 12
  insured : List Insurance := allInsurances
  monthlyWages : List Nat := [3000]
  viaBank : Bool := true
  deriving DecidableEq, Repr

@[legal_model] def Worker.disabled (w : Worker) : Bool :=
  w.workingAge && match w.card with
    | .disability => true
    | .veteran g => decide (1 ≤ g ∧ g ≤ 8)
    | .noCard => false

/-- 第一条（五）: own product; another welfare unit's GOODS not under a non-welfare
    trademark; nothing else. -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive Supplied where
  | own | otherWelfareGoods (welfareMark : Bool) | otherWelfareWorksOrService | other
  deriving DecidableEq, Repr

@[legal_model] def Supplied.ok : Supplied → Bool
  | .own => true
  | .otherWelfareGoods m => m
  | _ => false

/-- 第一条（一）至（五） computed from the staff list and the local minimum wage
    (`minimum`, external figure). -/
@[legal_model] def welfareUnitOf (ws : List Worker) (minimum : Nat) (s : Supplied) : Bool :=
  let staff := ws.filter (·.employed)
  let placed := staff.filter (·.disabled)
  welfareUnit placed.length staff.length
    (placed.all (fun w => decide (12 ≤ w.contractMonths)))
    (placed.all (fun w => allInsurances.all (fun i => w.insured.contains i)))
    (placed.all (fun w => w.viaBank && !w.monthlyWages.isEmpty &&
      w.monthlyWages.all (fun x => decide (minimum ≤ x))))
    s.ok

/-- The 25% test is meaningful: placed persons are among the staff. -/
theorem placed_le_staff (ws : List Worker) :
    ((ws.filter (·.employed)).filter (·.disabled)).length ≤ (ws.filter (·.employed)).length :=
  List.length_filter_le _ _

theorem welfare_needs_ten (ws : List Worker) (m : Nat) (s : Supplied)
    (h : welfareUnitOf ws m s = true) :
    10 ≤ ((ws.filter (·.employed)).filter (·.disabled)).length := by
  unfold welfareUnitOf at h
  exact (welfare_headcount _ _ _ _ _ _ h).1

theorem card_grades :
    Worker.disabled { card := .veteran 8 } = true ∧ Worker.disabled { card := .veteran 9 } = false ∧
    Worker.disabled { card := .disability, workingAge := false } = false := by decide

/-- One placed person on an 11-month contract defeats the unit; ten on 12 months
    with 30 others pass; another welfare unit's service never counts. -/
theorem welfare_examples :
    let d : Worker := { card := .disability }
    let o : Worker := {}
    welfareUnitOf (List.replicate 10 d ++ List.replicate 30 o) 2000 .own = true ∧
    welfareUnitOf (List.replicate 9 d ++ [{ d with contractMonths := 11 }] ++ List.replicate 30 o)
      2000 .own = false ∧
    welfareUnitOf (List.replicate 10 d ++ List.replicate 31 o) 2000 .own = false ∧
    welfareUnitOf (List.replicate 10 d) 3001 .own = false ∧
    welfareUnitOf (List.replicate 10 d) 2000 .otherWelfareWorksOrService = false ∧
    welfareUnitOf (List.replicate 10 d) 2000 (.otherWelfareGoods false) = false := by decide

/-! ## 141号第二条: untrue declaration and publication in 招标投标法 works -/

/-- 141号第二条第三款: "依照《政府采购法》第七十七条第一款". No works carve-out. -/
@[legal_model] def welfareFalseRoute (untrue : Bool) (gain : Nat) (serious crime : Bool) : FalseDeclaration :=
  if untrue then .gpl77 (Contest.supplier [.falseBid true] {} gain serious crime) else .noFinding

/-- 只是本项目定义的计算结果（review3 r4 问题7）：三项结论分别来自 `art20`、
    `welfareFalseRoute`、`pubTime` 手写的分支，定理不证明原文之间有冲突。对照原文：
    46号第20条第二款把招标投标法工程中不实的中小企业声明函转招标投标法，141号第二条
    第三款写"依照《政府采购法》第七十七条第一款"，没有工程例外；两份文件各有明文，
    属各自的规定，不是本项目证出的矛盾。 -/
theorem welfare_works_route_differs (g : Nat) (s c : Bool) :
    art20 true true g s c = .tenderLaw ∧ welfareFalseRoute true g s c ≠ .tenderLaw ∧
    pubTime .smeDeclaration true = .atCandidates ∧ pubTime .welfareDeclaration true = .withResult := by
  simp [art20, welfareFalseRoute, pubTime]

theorem welfare_route_matches_46_outside_works (g : Nat) (s c : Bool) (u : Bool) :
    welfareFalseRoute u g s c = art20 false u g s c := by
  cases u <;> simp [welfareFalseRoute, art20]

/-! ## 财库〔2019〕9号第二条, 19号附件注1-3: certificates -/

@[legal_model] structure GreenCert where
  designated : Bool
  validFrom : Nat
  validTo : Nat
  grade : Nat := 2
  oldStandard : Bool := false
  deriving DecidableEq, Repr

/-- 9号第二条: issued by a state-designated certifier and "处于有效期之内" on `d`. -/
@[legal_model] def greenCertInForce (c : GreenCert) (d : Nat) : Bool :=
  c.designated && decide (c.validFrom ≤ d ∧ d ≤ c.validTo)

/-- 19号附件注1 (grade 2 or better under the current standard) and 注2 (a cert under
    a superseded standard is usable "至2019年6月1日"). -/
@[legal_model] def energyCertUsable (c : GreenCert) (d : Nat) : Bool :=
  greenCertInForce c d && decide (1 ≤ c.grade ∧ c.grade ≤ 2) &&
    (!c.oldStandard || decide (d ≤ 20190601))

theorem old_standard_expired (c : GreenCert) (d : Nat) (h : 20190601 < d) (ho : c.oldStandard = true) :
    energyCertUsable c d = false := by
  simp [energyCertUsable, ho, Nat.not_le.mpr h]

/-- A ★ item with an expired certificate is inadmissible (9号第二条 with `admissible`). -/
theorem expired_mandatory :
    let c : GreenCert := { designated := true, validFrom := 20220101, validTo := 20250101 }
    admissible ⟨.mandatory, energyCertUsable c 20250102⟩ = false ∧
    admissible ⟨.mandatory, energyCertUsable c 20250101⟩ = true ∧
    energyCertUsable { c with grade := 3 } 20240101 = false := by decide

/-! ## 19号、18号附件: the lists -/

/-- Codes of the 政府采购品目分类目录 as numbers: the digits after "A" prefixed by 1
    (A02010104 ↦ 102010104), which keeps leading zeros. `sub` numbers the products
    named under one code in list order (0 when the code names one product). -/
@[legal_model] structure EnergyEntry where
  code : Nat
  sub : Nat
  star : Bool
  deriving DecidableEq, Repr

/-- 财库〔2019〕19号附件, transcribed from the PDF text layer (18 serial rows, 43
    products; ★ on a parent code is carried to its products). -/
@[legal_model] def energyList : List EnergyEntry :=
  [⟨102010104, 0, true⟩, ⟨102010105, 0, true⟩, ⟨102010107, 0, true⟩,
   ⟨10201060101, 0, false⟩, ⟨10201060102, 0, true⟩, ⟨10201060104, 0, true⟩,
   ⟨10201060401, 0, true⟩, ⟨10201060901, 0, false⟩, ⟨1020202, 0, false⟩,
   ⟨1020204, 0, false⟩, ⟨102051901, 0, false⟩,
   -- ★A02052301 制冷压缩机: 冷水机组, 水源热泵机组, 溴化锂吸收式冷水机组
   ⟨102052301, 1, true⟩, ⟨102052301, 2, true⟩, ⟨102052301, 3, true⟩,
   -- ★A02052305 空调机组: 多联式 (>14000W), 单元式 (>14000W)
   ⟨102052305, 1, true⟩, ⟨102052305, 2, true⟩,
   ⟨102052309, 0, true⟩, ⟨102052399, 0, false⟩, ⟨1020601, 0, false⟩, ⟨1020602, 0, false⟩,
   ⟨1020609, 0, true⟩, ⟨10206180101, 0, false⟩,
   -- ★A0206180203 空调机: 房间空气调节器, 多联式 (≤14000W), 单元式 (≤14000W)
   ⟨10206180203, 1, true⟩, ⟨10206180203, 2, true⟩, ⟨10206180203, 3, true⟩,
   ⟨10206180301, 0, false⟩,
   -- A02061808 热水器: ★电热水器, 燃气热水器, 热泵热水器, 太阳能热水系统
   ⟨102061808, 1, true⟩, ⟨102061808, 2, false⟩, ⟨102061808, 3, false⟩, ⟨102061808, 4, false⟩,
   -- A020619 照明设备: ★普通照明用双端荧光灯, LED道路/隧道, LED筒灯, 非定向自镇流LED灯
   ⟨1020619, 1, true⟩, ⟨1020619, 2, false⟩, ⟨1020619, 3, false⟩, ⟨1020619, 4, false⟩,
   ⟨102091001, 0, true⟩, ⟨102091107, 0, true⟩, ⟨1031210, 0, false⟩,
   -- ★A060805 便器: 坐便器, 蹲便器, 小便器
   ⟨1060805, 1, true⟩, ⟨1060805, 2, true⟩, ⟨1060805, 3, true⟩,
   ⟨1060806, 0, true⟩, ⟨1060807, 0, false⟩, ⟨1060810, 0, false⟩]

/-- 财库〔2019〕18号附件: leaf codes (50 serial rows, 91 codes; the 人造板表面装饰板
    entry appears twice under one code). No ★. -/
@[legal_model] def envList : List Nat :=
  [102010103, 102010104, 102010105, 102010107, 102010108, 102010109,
   102010199, 10201060101, 10201060102, 10201060103, 10201060104, 10201060401,
   10201060499, 10201060901, 1020202, 1020201, 1020204, 102021001,
   1020301, 102030501, 102030599, 102030601, 102030799, 102052301,
   102052305, 102052309, 10206180203, 102061808, 102061908, 102081001,
   102091001, 102091003, 1060101, 1060104, 1060199, 1060201,
   1060205, 1060299, 1060301, 1060302, 1060399, 1060499,
   1060501, 1060503, 1060599, 1060601, 1060602, 1060701,
   1060702, 1060804, 1060805, 1060806, 10609, 10610,
   10699, 1070101, 1090101, 1090201, 110020301, 110020302,
   110020303, 110020304, 110020399, 110020404, 110030102, 110030301,
   110030402, 110030403, 110030501, 110030503, 110030701, 110030704,
   110030705, 110030799, 110030901, 110030903, 110030906, 110031001,
   110031002, 1100601, 110039901, 110060202, 110060203, 110060299,
   110060499, 1100699, 1100701, 1100702, 1170108, 1170112,
   1180201]

@[legal_model] def energyListing (code sub : Nat) : Listing :=
  match energyList.find? (fun e => e.code == code && e.sub == sub) with
  | some e => if e.star then .mandatory else .priority
  | none => .unlisted

@[legal_model] def envListing (code : Nat) : Listing := if envList.contains code then .priority else .unlisted

theorem list_sizes :
    energyList.length = 43 ∧ (energyList.filter (·.star)).length = 24 ∧ envList.length = 91 := by
  decide

/-- Each entry resolves to the `listing` of `Policy.Green` (also shows no two entries
    share a key with different ★). -/
theorem energy_agrees_listing :
    energyList.all (fun e => energyListing e.code e.sub == listing .energy true e.star) = true := by
  decide

theorem env_list_never_mandatory (c : Nat) : envListing c ≠ .mandatory := by
  unfold envListing; split <;> simp

/-- The code alone does not decide: under A02061808 the electric water heater is
    mandatory, the gas heater only priority. -/
theorem code_alone_insufficient :
    energyListing 102061808 1 = .mandatory ∧ energyListing 102061808 2 = .priority ∧
    energyListing 102061808 0 = .unlisted := by decide

/-- A desktop computer sits on both lists: mandatory (energy certificate needed to be
    bought at all) and priority (environmental-label certificate gives a preference). -/
theorem desktop_both :
    energyListing 102010104 0 = .mandatory ∧ envListing 102010104 = .priority ∧
    energyListing 1060101 0 = .unlisted ∧ envListing 1060101 = .priority := by decide

/-! ## 国办发〔2025〕34号第一部分: minor operations and the timetable -/

/-- 第一部分（一）1–4 are minor operations; anything else is `substantive`, whose
    result (new product with new name and characteristics, or 5. "其他") is judged. -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive OpKind where | keepState | packDisplay | markLabel | simpleFinish | substantive
  deriving DecidableEq, Repr

@[legal_model] def OpKind.minor : OpKind → Bool
  | .substantive => false
  | _ => true

@[legal_model] def attributeChanged (ops : List OpKind) (newProduct : Bool) : Bool :=
  ops.any (fun o => !o.minor) && newProduct

theorem minor_ops_not_domestic (ops : List OpKind) (h : ops.all OpKind.minor = true) (nb : Bool)
    (p : ProductFacts) (hp : p.transformed = attributeChanged ops nb) : isDomestic p = false := by
  have : ops.any (fun o => !o.minor) = false := by
    simp only [List.all_eq_true] at h
    exact List.any_eq_false.mpr (fun o ho => by simp [h o ho])
  have ht : p.transformed = false := by simp [hp, attributeChanged, this]
  cases e : isDomestic p
  · rfl
  · exact absurd (transformed_necessary p e) (by simp [ht])

/-- A product requirement under 第一部分 last paragraph: issued within 5 years of
    2026-01-01, with a 3–5 year transition. -/
@[legal_model] structure ProductRule where
  issued : Nat
  transitionYears : Nat
  ratio : Nat
  deriving DecidableEq, Repr

@[legal_model] def ProductRule.lawful (r : ProductRule) : Bool :=
  decide (20260101 ≤ r.issued ∧ r.issued ≤ 20301231 ∧ 3 ≤ r.transitionYears ∧ r.transitionYears ≤ 5)

@[legal_model] def ProductRule.binding (r : ProductRule) : Nat := r.issued + 10000 * r.transitionYears

/-- The ratio required on `d`; before the transition ends the product is
    "视同本国产品" on (一) alone (`transition_deems`). -/
@[legal_model] def requiredAt (rule : Option ProductRule) (d : Nat) : Option Nat :=
  rule.bind (fun r => if r.binding ≤ d then some r.ratio else none)

theorem no_ratio_before_2029 (r : ProductRule) (h : r.lawful = true) (d : Nat) (hd : d < 20290101) :
    requiredAt (some r) d = none := by
  simp only [ProductRule.lawful, decide_eq_true_eq] at h
  have : ¬ r.binding ≤ d := by unfold ProductRule.binding; omega
  simp [requiredAt, this]

theorem latest_binding (r : ProductRule) (h : r.lawful = true) : r.binding ≤ 20351231 := by
  simp only [ProductRule.lawful, decide_eq_true_eq] at h
  unfold ProductRule.binding; omega

theorem deemed_in_transition (r : ProductRule) (h : r.lawful = true) (d : Nat) (hd : d < 20290101)
    (p : ProductFacts) (hp : p.required = requiredAt (some r) d) : isDomestic p = p.transformed := by
  rw [no_ratio_before_2029 r h d hd] at hp
  exact transition_deems p hp

/-! ## 34号第三部分: the deduction base computed from the quote -/

@[legal_model] structure DomLine where
  product : Product
  quote : Nat
  deriving DecidableEq, Repr

/-- A supplier's quote: product lines and the service part (services projects). -/
@[legal_model] structure DomQuote where
  lines : List DomLine
  serviceFee : Nat := 0
  declared : Bool
  deriving DecidableEq, Repr

@[legal_model] def DomQuote.offer (q : DomQuote) : DomOffer := ⟨q.lines.map (·.product), q.declared⟩
@[legal_model] def DomQuote.goodsQuote (q : DomQuote) : Nat := (q.lines.map (·.quote)).sum
@[legal_model] def DomQuote.total (q : DomQuote) : Nat := q.goodsQuote + q.serviceFee

/-- 第三部分: 20% on the product's quote (one product) or on "全部产品的总报价" (80%
    test met); never on the service part. `none` where the text is silent. -/
@[legal_model] def domesticProfile (sme : Nat) (c : Bool) (q : DomQuote) : Option Profile :=
  match domesticTreatment c q.offer with
  | .none => some { sme := sme }
  | .whole => some { sme := sme, domestic := 2000, domesticBase := some q.goodsQuote }
  | .unspecified => none

theorem service_fee_never_deducted (sme : Nat) (c : Bool) (q : DomQuote) (p : Profile)
    (h : domesticProfile sme c q = some p) : p.domestic * p.base q.total ≤ 2000 * q.goodsQuote := by
  unfold domesticProfile at h
  split at h <;> simp at h <;> subst h
  · simp
  · simp only [Profile.base, Option.getD_some]
    exact Nat.mul_le_mul_left _ (Nat.min_le_left _ _)

/-- For a pure goods quote the computed base is the whole quote, as `Policy.Stack`
    assumed with `domesticBase := none`. -/
theorem pure_goods_whole (sme : Nat) (c : Bool) (q : DomQuote) (hq : q.serviceFee = 0)
    (h : domesticTreatment c q.offer = .whole) :
    (domesticProfile sme c q).map (evalScaled q.total) =
      some (evalScaled q.total { sme := sme, domestic := 2000 }) := by
  simp [domesticProfile, h, evalScaled, Profile.cut, Profile.base, DomQuote.total, hq]

/-- Mixed services example. goods 30 (domestic), service 70,
    small/micro 10%: 100 − 10 − 6 = 84. -/
theorem services_example :
    let q : DomQuote := { lines := [⟨{ domestic := true }, 30⟩], serviceFee := 70, declared := true }
    (domesticProfile 1000 true q).map (evalScaled q.total) = some (84 * 10000) := by decide

/-! ## 34号第四部分（三）（四）: equal treatment and treaties -/

/-- 第四部分（三）: 指定品牌, 限制品牌注册地, 限制品牌所有者, and differences by 所有制形式、
    组织形式、股权结构、投资者国别 are barred outright; "其他不合理条件" is judged. -/
@[legal_auxiliary "分项核验的事实编码，具体规则由使用该参数的法源绑定函数给出。"]
inductive DomClause where
  | designatedBrand | brandSeat | brandOwner | ownershipForm | orgForm | equityStructure
  | investorCountry | otherCondition | neutral
  deriving DecidableEq, Repr

@[legal_model] def domClauseVerdict : DomClause → Option Bool
  | .neutral => some true
  | .otherCondition => none
  | _ => some false

@[legal_model] def domClausesOK (cs : List DomClause) : Option Bool :=
  if cs.any (fun c => domClauseVerdict c == some false) then some false
  else if cs.all (fun c => domClauseVerdict c == some true) then some true
  else none

theorem enumerated_barred (c : DomClause) (h1 : c ≠ .neutral) (h2 : c ≠ .otherCondition) :
    domClauseVerdict c = some false := by
  cases c <;> simp_all [domClauseVerdict]

theorem dom_clause_examples :
    domClausesOK [.neutral, .investorCountry] = some false ∧
    domClausesOK [.neutral, .otherCondition] = none ∧ domClausesOK [.neutral] = some true := by
  decide

/-- 第四部分（四）: a treaty rule, where one applies, replaces the domestic result. -/
@[legal_model] def treatyApplied (treaty : Option DomResult) (r : DomResult) : DomResult := treaty.getD r

theorem treaty_overrides (t r : DomResult) : treatyApplied (some t) r = t ∧ treatyApplied none r = r :=
  ⟨rfl, rfl⟩

/-! ## 34号第五部分: disputes, corrected -/

/-- 第五部分 with (三) split: a KEY COMPONENT dispute is settled by the (一) rules for
    that component (`keyMake`, `keyEvidence`), a KEY PROCESS dispute by records. -/
@[legal_model] def keepsDomestic2 (m keyMake : Make) (e keyEvidence : DisputeEvidence) (p : ProductFacts)
    (originDisputed ratioDisputed keyComponentDisputed keyProcessDisputed : Bool) : Bool :=
  (!originDisputed || originSettled m e) &&
  (!ratioDisputed || (e.accountsProvided &&
     ratioMet p.required (domesticPartCost p.parts) p.productCost)) &&
  (!keyComponentDisputed || originSettled keyMake keyEvidence) &&
  (!keyProcessDisputed || e.keyProcessRecords)

/-- 旧版已修正，现与 `keepsDomestic2` 一致：`Formal.Policy.keepsDomestic` now takes the
    key-component dispute separately and settles it by the (一) origin rule, so the two
    agree on every input (its `keyDisputed` is the key-process dispute). -/
theorem key_component_rule_differs (m km : Make) (e ke : DisputeEvidence) (p : ProductFacts)
    (o r kc kp : Bool) :
    keepsDomestic2 m km e ke p o r kc kp = keepsDomestic m e p o r kp kc km ke := by
  simp only [keepsDomestic2, keepsDomestic]

theorem keepsDomestic2_process (m : Make) (e k : DisputeEvidence) (p : ProductFacts) (o r : Bool) :
    keepsDomestic2 m m e k p o r false true = keepsDomestic m e p o r true := by
  simp [keepsDomestic2, keepsDomestic]

/-- 第五部分（二）second limb: a dispute over "采购项目或采购包中本国产品成本占比" (the
    80% test) is lost without accounts, or if the accounts show less than 80%. -/
@[legal_model] def afterShareDispute (disputed accounts : Bool) (o : DomOffer) (r : DomResult) : DomResult :=
  if disputed && !(accounts && decide (0 < o.allCost ∧ 80 * o.allCost ≤ 100 * o.domesticCost))
  then .none else r

theorem share_dispute_examples :
    let o : DomOffer := { declared := true,
                          products := [{ domestic := true, cost := 80 }, { domestic := false, cost := 20 }] }
    let o2 : DomOffer := { declared := true,
                           products := [{ domestic := true, cost := 79 }, { domestic := false, cost := 21 }] }
    afterShareDispute true true o (domesticTreatment true o) = .whole ∧
    afterShareDispute true false o (domesticTreatment true o) = .none ∧
    afterShareDispute true true o2 .whole = .none ∧
    afterShareDispute false false o .whole = .whole := by decide

/-! ## 34号附件1: 一级 or 二级 accounting -/

/-- A 一级组件 with its own origin and its 二级组件 (`children` empty = indivisible,
    "视同二级组件"). -/
@[legal_model] structure Level1 where
  cost : Nat
  madeInChina : Bool
  children : List Part := []
  deriving DecidableEq, Repr

@[legal_model] def Level1.asLevel2 (l : Level1) : List Part :=
  if l.children.isEmpty then [⟨l.cost, l.madeInChina⟩] else l.children

/-- 附件1正文: 二级 accounting (default) or 一级 accounting (when it "能够满足判定需求",
    a judgment). -/
@[legal_model] def level2Domestic (ls : List Level1) : Nat := domesticPartCost (ls.flatMap Level1.asLevel2)
@[legal_model] def level1Domestic (ls : List Level1) : Nat := domesticPartCost (ls.map (fun l => ⟨l.cost, l.madeInChina⟩))

-- 建议口径（律师清单第100条，待律师确认）：按二级组件核算（附件1"一般按照其二级组件的相关成本进行核算"）；另一读法：`level1Suffices := true`
/-- 附件1的核算层级。`level1Suffices`：按一级组件核算"能够满足…判定需求"（判断，默认否）。 -/
@[legal_model] def levelDomestic (ls : List Level1) (level1Suffices : Bool := false) : Nat :=
  if level1Suffices then level1Domestic ls else level2Domestic ls

theorem indivisible_agree (ls : List Level1) (h : ∀ l ∈ ls, l.children = []) :
    level2Domestic ls = level1Domestic ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have hl : l.children = [] := h l (by simp)
    have ih' := ih (fun x hx => h x (by simp [hx]))
    unfold level2Domestic level1Domestic at *
    simp only [List.flatMap_cons, List.map_cons, Level1.asLevel2, hl, List.isEmpty_nil, ite_true]
    rw [show ([⟨l.cost, l.madeInChina⟩] : List Part) ++ ls.flatMap Level1.asLevel2 =
      ⟨l.cost, l.madeInChina⟩ :: ls.flatMap Level1.asLevel2 from rfl, part_cost_cons, part_cost_cons, ih']

/-- The choice of level can move the result either way: a Chinese-assembled 一级
    component with an imported part counts more at 一级; a foreign-assembled one with
    a Chinese part counts more at 二级. -/
theorem level_choice_both_ways :
    let a : Level1 := ⟨100, true, [⟨60, false⟩, ⟨40, true⟩]⟩
    let b : Level1 := ⟨100, false, [⟨70, true⟩, ⟨30, false⟩]⟩
    level1Domestic [a] = 100 ∧ level2Domestic [a] = 40 ∧
    level1Domestic [b] = 0 ∧ level2Domestic [b] = 70 := by decide

/-! ## 34号附件2: one entry per product, key notes 4 and 5 separately -/

/-- What applies to one product: ratio in force (注3), key component requirement
    (注4), key process requirement (注5), whether it has a model number (注1). -/
@[legal_model] structure LineReq where
  required : Option Nat := none
  keyComponentRequired : Bool := false
  keyProcessRequired : Bool := false
  hasModel : Bool := false
  deriving DecidableEq, Repr

@[legal_model] structure DomDeclLine where
  factory : Bool
  ratio : Option Nat := none
  keyComponent : Bool := false
  keyProcess : Bool := false
  modelStated : Bool := false
  deriving DecidableEq, Repr

@[legal_model] def declLineOK (r : LineReq) (l : DomDeclLine) : Bool :=
  l.factory &&
  (match r.required with
   | none => true
   | some x => l.ratio == some x) &&
  (!r.keyComponentRequired || l.keyComponent) && (!r.keyProcessRequired || l.keyProcess) &&
  (!r.hasModel || l.modelStated)

/-- Every product offered has its own entry. -/
@[legal_model] def domDeclOK (rs : List LineReq) (ls : List DomDeclLine) : Bool :=
  rs.length == ls.length && (rs.zip ls).all (fun p => declLineOK p.1 p.2)

/-- 旧版已修正，现与 `declLineOK` 一致：`Formal.Policy.declarationFormOK` now judges
    注4 and 注5 separately, so on every line without a model-number requirement the two
    agree (注1, the model entry, is only in `declLineOK`). -/
theorem separate_key_notes (r : LineReq) (l : DomDeclLine) (h : r.hasModel = false) :
    declLineOK r l =
      declarationFormOK r.required r.keyComponentRequired
        { factory := l.factory, ratio := l.ratio, keyComponent := l.keyComponent,
          keyProcess := l.keyProcess } r.keyProcessRequired := by
  obtain ⟨req, kc, kp, hm⟩ := r
  cases req <;> simp_all [declLineOK, declarationFormOK]

theorem missing_entry_fails :
    domDeclOK [{}, {}] [{ factory := true }] = false ∧
    domDeclOK [{}, { hasModel := true }] [{ factory := true }, { factory := true }] = false ∧
    domDeclOK [{}, { hasModel := true }] [{ factory := true }, { factory := true, modelStated := true }] = true := by
  decide

end RuleGauge.Deepen.Policy

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Deepen.Policy

@[legal_model] def ruleCK2046002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 2, "条文"⟩,
      "本办法所称中小企业，是指在中华人民共和国境内依法设立，依据国务院批准的中小企业划分标准确定的中型企业、小型企业和微型企业，但与大企业的负责人为同一人，或者与大企业存在直接控股、管理关系的除外。符合中小企业划分标准的个体工商户，在政府采购活动中视同中小企业。"⟩
    methods := [.literal, .systematic]
    conclusion := "境内依法设立的中小微划型（300号十六类行业从业人员、营业收入、资产总额门槛及“或”“且”组合）与但书排除及个体工商户同等划型"
    scopeNote := "仅剩判断：是否境内依法设立、与大企业负责人是否同一人、是否存在直接控股或管理关系、所属行业（采购文件明确的行业；300号第六条本规定以外行业参照划型时套用哪一行）、从业人员营业收入资产总额数据的真实性（300号第五条以统计部门数据为依据）；门槛按工信部联企业〔2011〕300号第四条（一）至（十六）编码 https://www.miit.gov.cn/zwgk/zcwj/wjfb/tz/art/2011/art_b46ab2e9d8484bbd9bea0f2dd1b7761a.html （与国务院公报2012年第2号 https://www.gov.cn/gongbao/content/2012/content_2041870.htm 核对一致）；2021年4月修订征求意见稿未见正式印发，不采用" }
  (
    @RuleGauge.Deepen.Policy.smeStatus,
    @RuleGauge.Deepen.Policy.SmeFacts.toMarks)

@[legal_model] def ruleCK2046004 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 4, "条文"⟩,
      "在政府采购活动中，供应商提供的货物、工程或者服务符合下列情形的，享受本办法规定的中小企业扶持政策：（一）在货物采购项目中，货物由中小企业制造，即货物由中小企业生产且使用该中小企业商号或者注册商标；（二）在工程采购项目中，工程由中小企业承建，即工程施工单位为中小企业；（三）在服务采购项目中，服务由中小企业承接，即提供服务的人员为中小企业依照《中华人民共和国劳动合同法》订立劳动合同的从业人员。在货物采购项目中，供应商提供的货物既有中小企业制造货物，也有大型企业制造货物的，不享受本办法规定的中小企业扶持政策。以联合体形式参加政府采购活动，联合体各方均为中小企业的，联合体视同中小企业。其中，联合体各方均为小微企业的，联合体视同小微企业。"⟩
    methods := [.literal, .systematic]
    conclusion := "货物看制造工程看施工服务看劳动合同人员；混供不享受；全小微联合体视同小微"
    scopeNote := "仅剩判断：货物是否由该企业生产并使用其商号或注册商标、工程施工单位是否为该企业、服务人员是否为其依劳动合同法订立劳动合同的从业人员；第二款字面（混供不享受）与第9条第二款在大企业+小微企业货物联合体上的张力已由财政部2021-02-20政策问答按第9条解决，模型按第9条处理，literalGoodsBar 只记字面读法(goods_joint_tension)；附1声明函列明“含联合体中的中小企业、签订分包意向协议的中小企业”，由小微成员就自己那一份签，不挡联合档(partner_ignores_form_wording)；formDeclarable 是本项目对“全部”的整份报价读法，只用于预留包准入" }
  (
    @RuleGauge.Deepen.Policy.formDeclarable,
    @RuleGauge.Deepen.Policy.jointStatus)

@[legal_model] def ruleCK1468002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck1468" "财政部司法部关于政府采购支持监狱企业发展有关问题的通知", "2014-06-10", 2, "第二部分"⟩,
      "二、在政府采购活动中，监狱企业视同小型、微型企业，享受预留份额、评审中价格扣除等政府采购促进中小企业发展的政府采购政策。向监狱企业采购的金额，计入面向中小企业采购的统计数据。"⟩
    methods := [.literal, .systematic]
    conclusion := "监狱企业视同小微享受价格扣除；模型只扣一次(类推141号第三条)；采购金额计入面向中小企业统计且一份合同只计一次"
    scopeNote := "仅剩判断：是否属监狱企业（见CK1468-001）；68号本条没有不重复享受的规定(141号有)，模型只扣一次(prison_overlap_silent)"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 4, "条文"⟩,
      "在政府采购活动中，供应商提供的货物、工程或者服务符合下列情形的，享受本办法规定的中小企业扶持政策：（一）在货物采购项目中，货物由中小企业制造，即货物由中小企业生产且使用该中小企业商号或者注册商标；（二）在工程采购项目中，工程由中小企业承建，即工程施工单位为中小企业；（三）在服务采购项目中，服务由中小企业承接，即提供服务的人员为中小企业依照《中华人民共和国劳动合同法》订立劳动合同的从业人员。在货物采购项目中，供应商提供的货物既有中小企业制造货物，也有大型企业制造货物的，不享受本办法规定的中小企业扶持政策。以联合体形式参加政府采购活动，联合体各方均为中小企业的，联合体视同中小企业。其中，联合体各方均为小微企业的，联合体视同小微企业。"⟩, .companionNorm, "货物看制造工程看施工服务看劳动合同人员；混供不享受；全小微联合体视同小微"⟩,
      ⟨⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 11, "条文"⟩,
      "中小企业参加政府采购活动，应当出具本办法规定的《中小企业声明函》（附1），否则不得享受相关中小企业扶持政策。任何单位和个人不得要求供应商提供《中小企业声明函》之外的中小企业身份证明文件。"⟩, .companionNorm, "未出具声明函不得享受且不得另要身份证明"⟩,
      ⟨⟨⟨.pending "procurement-ck17141" "关于促进残疾人就业政府采购政策的通知", "2017-10-01", 3, "第三部分"⟩,
      "三、在政府采购活动中，残疾人福利性单位视同小型、微型企业，享受预留份额、评审中价格扣除等促进中小企业发展的政府采购政策。向残疾人福利性单位采购的金额，计入面向中小企业采购的统计数据。残疾人福利性单位属于小型、微型企业的，不重复享受政策。"⟩, .companionNorm, "视同小微享受价格扣除且属小微的不重复享受；采购金额计入面向中小企业统计且一份合同只计一次"⟩] }
  (
    @RuleGauge.Deepen.Policy.reservedAdmits,
    @RuleGauge.Deepen.Policy.microAmount)

@[legal_model] def ruleCK2046006 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 6, "条文"⟩,
      "主管预算单位应当组织评估本部门及所属单位政府采购项目，统筹制定面向中小企业预留采购份额的具体方案，对适宜由中小企业提供的采购项目和采购包，预留采购份额专门面向中小企业采购，并在政府采购预算中单独列示。符合下列情形之一的，可不专门面向中小企业预留采购份额：（一）法律法规和国家有关政策明确规定优先或者应当面向事业单位、社会组织等非企业主体采购的；（二）因确需使用不可替代的专利、专有技术，基础设施限制，或者提供特定公共服务等原因，只能从中小企业之外的供应商处采购的；（三）按照本办法规定预留采购份额无法确保充分供应、充分竞争，或者存在可能影响政府采购目标实现的情形；（四）框架协议采购项目；（五）省级以上人民政府财政部门规定的其他情形。除上述情形外，其他均为适宜由中小企业提供的情形。"⟩
    methods := [.literal, .systematic]
    conclusion := "五种可不预留情形与“适宜由中小企业提供”互补且穷尽；达限项目有任一情形即不预留，无情形则必入预留或待核"
    scopeNote := "仅剩判断：第二款（一）至（四）项事实（政策明定面向非企业主体、确需不可替代专利专有技术等、预留无法确保充分供应充分竞争、框架协议）、省级以上财政部门规定的其他情形的内容、项目是否适宜由中小企业提供；主管预算单位统筹方案的具体安排属裁量；（五）项须省级以上财政部门规定，市县规定不构成例外(city_rule_not_exception)" }
  (
    @RuleGauge.Deepen.Policy.RuleLevel.provincialOrAbove,
    @RuleGauge.Deepen.Policy.exceptedBy,
    @RuleGauge.Deepen.Policy.art6BudgetOK)

@[legal_model] def ruleCK2046008 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 8, "条文"⟩,
      "超过200万元的货物和服务采购项目、超过400万元的工程采购项目中适宜由中小企业提供的，预留该部分采购项目预算总额的30%以上专门面向中小企业采购，其中预留给小微企业的比例不低于60%。预留份额通过下列措施进行：（一）将采购项目整体或者设置采购包专门面向中小企业采购；（二）要求供应商以联合体形式参加采购活动，且联合体中中小企业承担的部分达到一定比例；（三）要求获得采购合同的供应商将采购项目中的一定比例分包给一家或者多家中小企业。组成联合体或者接受分包合同的中小企业与联合体内其他企业、分包企业之间不得存在直接控股、管理关系。"⟩
    methods := [.literal, .systematic]
    conclusion := "预留30%以上且小微不低于60%及三种预留方式和控股管理排除"
    scopeNote := "仅剩判断：项目是否适宜由中小企业提供、中小企业与联合体内其他企业或分包企业是否存在直接控股管理关系；预留方式与比例的选择属采购人裁量；（二）（三）项“一定比例”无下限(measure_ratio_no_floor)" }
  (
    @RuleGauge.Deepen.Policy.Way.pct,
    @RuleGauge.Deepen.Policy.ReserveLine.scaled,
    @RuleGauge.Deepen.Policy.art8Base,
    @RuleGauge.Deepen.Policy.art8OK)

@[legal_model] def ruleCK2046009 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 9, "条文"⟩,
      "对于经主管预算单位统筹后未预留份额专门面向中小企业采购的采购项目，以及预留份额项目中的非预留部分采购包，采购人、采购代理机构应当对符合本办法规定的小微企业报价给予6%—10%（工程项目为3%—5%）的扣除，用扣除后的价格参加评审。适用招标投标法的政府采购工程建设项目，采用综合评估法但未采用低价优先法计算价格分的，评标时应当在采用原报价进行评分的基础上增加其价格得分的3%—5%作为其价格分。接受大中型企业与小微企业组成联合体或者允许大中型企业向一家或者多家小微企业分包的采购项目，对于联合协议或者分包意向协议约定小微企业的合同份额占到合同总金额30%以上的，采购人、采购代理机构应当对联合体或者大中型企业的报价给予2%-3%（工程项目为1%—2%）的扣除，用扣除后的价格参加评审。适用招标投标法的政府采购工程建设项目，采用综合评估法但未采用低价优先法计算价格分的，评标时应当在采用原报价进行评分的基础上增加其价格得分的1%—2%作为其价格分。组成联合体或者接受分包的小微企业与联合体内其他企业、分包企业之间存在直接控股、管理关系的，不享受价格扣除优惠政策。价格扣除比例或者价格分加分比例对小型企业和微型企业同等对待，不作区分。具体采购项目的价格扣除比例或者价格分加分比例，由采购人根据采购标的相关行业平均利润率、市场竞争状况等，在本办法规定的幅度内确定。"⟩
    methods := [.literal, .systematic]
    conclusion := "非预留价格扣除两档、联合档须有大中型企业一方（联合体有大中型成员；分包须由大中型企业作为投标人向小微企业分包，小微企业向上分包或全小微成员联合体不得联合档）、联合体分包30%份额门槛、控股管理排除、小型微型同等(第三款)、采购人在幅度内定比例、扣后价只用于评审；2021-01-01施行日前公告的不适用"
    scopeNote := "仅剩判断：成员是否属“大中型企业”（境外设立或落入第2条但书的企业模型一并按非小微处理，未单列）、分包报价中谁是投标人（模型约定 parts 第一项为投标人）；具体比例依行业平均利润率、市场竞争状况在幅度内确定（裁量）；工程价格分加分后可超过价格分满分，原文未设上限(points_can_exceed_full)" }
  (
    @RuleGauge.Deepen.Policy.worksVariant,
    @RuleGauge.Deepen.Policy.lowest,
    @RuleGauge.Deepen.Policy.worksScore)

@[legal_model] def ruleCK2046010 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 10, "条文"⟩,
      "采购人应当严格按照本办法规定和主管预算单位制定的预留采购份额具体方案开展采购活动。预留份额的采购项目或者采购包，通过发布公告方式邀请供应商后，符合资格条件的中小企业数量不足3家的，应当中止采购活动，视同未预留份额的采购项目或者采购包，按照本办法第九条有关规定重新组织采购活动。"⟩
    methods := [.literal, .systematic]
    conclusion := "预留包符合条件中小企业不足3家中止并按非预留重组"
    scopeNote := "仅剩判断：各供应商是否符合资格条件、是否为中小企业；非以公告方式邀请的预留包不足3家时原文未规定(uninvited_silent)" }
  @RuleGauge.Deepen.Policy.reservedAfterInvite

@[legal_model] def ruleCK2046012 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 12, "条文"⟩,
      "采购项目涉及中小企业采购的，采购文件应当明确以下内容：（一）预留份额的采购项目或者采购包，明确该项目或相关采购包专门面向中小企业采购，以及相关标的及预算金额；（二）要求以联合体形式参加或者合同分包的，明确联合协议或者分包意向协议中中小企业合同金额应当达到的比例，并作为供应商资格条件；（三）非预留份额的采购项目或者采购包，明确有关价格扣除比例或者价格分加分比例；（四）规定依据本办法规定享受扶持政策获得政府采购合同的，小微企业不得将合同分包给大中型企业，中型企业不得将合同分包给大型企业；（五）采购人认为具备相关条件的，明确对中小企业在资金支付期限、预付款比例等方面的优惠措施；（六）明确采购标的对应的中小企业划分标准所属行业；（七）法律法规和省级以上人民政府财政部门规定的其他事项。"⟩
    methods := [.literal, .systematic]
    conclusion := "文件须写明预留、份额比例、扣除比例、禁止向上分包与所属行业"
    scopeNote := "仅剩判断：第五项采购人是否认为具备在资金支付期限、预付款比例等方面给予优惠的条件；第七项为法律法规和省级以上财政部门规定的其他事项，内容不在本文" }
  @RuleGauge.Deepen.Policy.art12OK

@[legal_model] def ruleCK2046016 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 16, "条文"⟩,
      "政府采购监督检查、投诉处理及政府采购行政处罚中对中小企业的认定，由货物制造商或者工程、服务供应商注册登记所在地的县级以上人民政府中小企业主管部门负责。中小企业主管部门应当在收到财政部门或者有关招标投标行政监督部门关于协助开展中小企业认定函后10个工作日内做出书面答复。"⟩
    methods := [.literal, .systematic]
    conclusion := "监督检查投诉处理行政处罚中由货物制造商或工程服务供应商注册地县级以上中小企业主管部门认定，收函后10个工作日内书面答复；评审中不适用"
    scopeNote := "仅剩判断：认定结论本身；工作日历由外部核定后输入(Contest.Calendar)" }
  (
    @RuleGauge.Deepen.Policy.assessmentDue,
    @RuleGauge.Deepen.Policy.assessmentOnTime)

@[legal_model] def ruleCK2046018 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 18, "条文"⟩,
      "主管预算单位应当自2022年起向同级财政部门报告本部门上一年度面向中小企业预留份额和采购的具体情况，并在中国政府采购网公开预留项目执行情况(附2)。未达到本办法规定的预留份额比例的，应当作出说明。"⟩
    methods := [.literal, .systematic]
    conclusion := "2022年起报告公开预留执行并对未达比例作说明"
    scopeNote := "仅剩判断：公开内容是否完整真实、说明是否充分；说明义务按第18条文义“本办法规定的预留份额比例”以46号30%衡量（默认，律师清单第98条），2022年下半年与2023年按40%预留的工程预留35%未达40%也不需说明(forty_shortfall_unexplained、floor18_years_consistent)；另一读法 .raisedBy19 对所有40%期间的工程按40%衡量" }
  (
    @RuleGauge.Deepen.Policy.execReportOK,
    @RuleGauge.Deepen.Policy.execReportFloor,
    @RuleGauge.Deepen.Policy.execReportOK19)

@[legal_model] def ruleCK2046019 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 19, "条文"⟩,
      "采购人未按本办法规定为中小企业预留采购份额，采购人、采购代理机构未按照本办法规定要求实施价格扣除或者价格分加分的，属于未按照规定执行政府采购政策，依照《中华人民共和国政府采购法》等国家有关规定追究法律责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "未按规定预留(专门面向或份额不达标)与价格扣除比例不符(少扣多扣)属未执行政府采购政策，接GPR68(三)→GPL71(10万元以下罚款)；预留一项只点名采购人"
    scopeNote := "仅剩判断：采购人实际是否按预留执行、实际扣除或加分比例（事实输入）、情节是否严重、是否涉嫌犯罪；责任人员处分与通报已含在 officeEffect 的 disciplineAndNotify" }
  @RuleGauge.Deepen.Policy.art19Outcome

@[legal_model] def ruleCK2046020 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 20, "条文"⟩,
      "供应商按照本办法规定提供声明函内容不实的，属于提供虚假材料谋取中标、成交，依照《中华人民共和国政府采购法》等国家有关规定追究相应责任。适用招标投标法的政府采购工程建设项目，投标人按照本办法规定提供声明函内容不实的，属于弄虚作假骗取中标，依照《中华人民共和国招标投标法》等国家有关规定追究相应责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "声明函不实即按GPL77(一)：5‰-10‰罚款、列入不良记录、1-3年禁入、中标成交无效；招投标工程转招标投标法；141号、34号同有明文，68号证明文件无"
    scopeNote := "仅剩判断：声明是否不实、罚款具体数额、违法所得、情节是否严重、是否构成犯罪、项目是否依法必须招标、是否给招标人造成损失；招标投标法第五十四条按1999年文本（2017年修正未改该条），同一不实声明走招标投标法较政府采购法轻(tender_route_lighter)；prison_only_without_clause 只是复述手写的 expressLiability 表，不是原文机器比对；68号无专门条款时不实证明仍按政府采购法第77条第一款（一）处理" }
  (
    @RuleGauge.Deepen.Policy.tl54,
    @RuleGauge.Deepen.Policy.art20Effect)

@[legal_model] def ruleCK2046022 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 22, "条文"⟩,
      "对外援助项目、国家相关资格或者资质管理制度另有规定的项目，不适用本办法。"⟩
    methods := [.literal, .systematic]
    conclusion := "对外援助及另有资格资质规定的项目既不预留也无价格扣除；施行日闸门与benefitRange一致"
    scopeNote := "仅剩判断：项目是否属对外援助、国家相关资格或资质管理制度是否另有规定" }
  (
    @RuleGauge.Deepen.Policy.in46,
    @RuleGauge.Deepen.Policy.scopedPublicationOK,
    @RuleGauge.Deepen.Policy.scopedArt14,
    @RuleGauge.Deepen.Policy.scopedArt19)

@[legal_model] def ruleCK2219003 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2219" "财政部关于进一步加大政府采购支持中小企业力度的通知", "2022-07-01", 3, "第三部分"⟩,
      "三、提高政府采购工程面向中小企业预留份额。400万元以下的工程采购项目适宜由中小企业提供的，采购人应当专门面向中小企业采购。超过400万元的工程采购项目中适宜由中小企业提供的，在坚持公开公正、公平竞争原则和统一质量标准的前提下，2022年下半年面向中小企业的预留份额由30%以上阶段性提高至40%以上。发展改革委会同相关工程招投标行政监督部门完善工程招投标领域落实政府采购支持中小企业政策相关措施。省级财政部门要积极协调发展改革、工业和信息化、住房和城乡建设、交通、水利、商务、铁路、民航等部门调整完善工程招投标领域有关标准文本、评标制度等规定和做法，并于2022年6月30日前将落实情况汇总报财政部。"⟩
    methods := [.literal, .systematic]
    conclusion := "工程400万以下专门面向中小企业及超过部分预留40%(2022年下半年)及其后延续：至2023年底全部工程，2024-07-04至2026年底限适用招标投标法工程，其后回落46号30%"
    scopeNote := "仅剩判断：是否“在坚持公开公正、公平竞争原则和统一质量标准的前提下”、项目是否适宜由中小企业提供；2023年后延续依发改体改〔2023〕1054号第8条转述工信部企业函〔2023〕4号(原文未取得)及国办发〔2024〕33号，非本文；2024-01-01至07-03无已发布的全国文件，代码默认待核（律师清单第36条；33号四(二)1用“延续至2026年底”，按30%理由不足），Gap2024.baseline 按46号30%；33号成文2024-06-29、发布2024-07-04，模型从发布日起按40%；非招标工程2024-07-04后按46号30%系推定；省级报告“6月30日前”按含当日" }
  @RuleGauge.Deepen.Policy.provincialReport19OK

@[legal_model] def ruleCK17141001 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck17141" "关于促进残疾人就业政府采购政策的通知", "2017-10-01", 1, "第一部分"⟩,
      "一、享受政府采购支持政策的残疾人福利性单位应当同时满足以下条件：（一）安置的残疾人占本单位在职职工人数的比例不低于25%（含25%），并且安置的残疾人人数不少于10人（含10人）；（二）依法与安置的每位残疾人签订了一年以上（含一年）的劳动合同或服务协议；（三）为安置的每位残疾人按月足额缴纳了基本养老保险、基本医疗保险、失业保险、工伤保险和生育保险等社会保险费；（四）通过银行等金融机构向安置的每位残疾人，按月支付了不低于单位所在区县适用的经省级人民政府批准的月最低工资标准的工资；（五）提供本单位制造的货物、承担的工程或者服务（以下简称产品），或者提供其他残疾人福利性单位制造的货物（不包括使用非残疾人福利性单位注册商标的货物）。前款所称残疾人是指法定劳动年龄内，持有《中华人民共和国残疾人证》或者《中华人民共和国残疾军人证（1至8级）》的自然人，包括具有劳动条件和劳动意愿的精神残疾人。在职职工人数是指与残疾人福利性单位建立劳动关系并依法签订劳动合同或者服务协议的雇员人数。"⟩
    methods := [.literal, .systematic]
    conclusion := "福利性单位五项条件含25%且不少于10人；第(五)项他单位产品只限福利性单位制造的货物且排除非福利性单位注册商标"
    scopeNote := "仅剩判断：是否在法定劳动年龄内（退休年龄由他法规定）、证件真伪、精神残疾人是否具有劳动条件和劳动意愿、合同社保工资记录是否属实、地方月最低工资标准数额（作输入）、产品是否本单位制造" }
  (
    @RuleGauge.Deepen.Policy.allInsurances,
    @RuleGauge.Deepen.Policy.Worker.disabled,
    @RuleGauge.Deepen.Policy.Supplied.ok,
    @RuleGauge.Deepen.Policy.welfareUnitOf)

@[legal_model] def ruleCK17141002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck17141" "关于促进残疾人就业政府采购政策的通知", "2017-10-01", 2, "第二部分"⟩,
      "二、符合条件的残疾人福利性单位在参加政府采购活动时，应当提供本通知规定的《残疾人福利性单位声明函》（见附件），并对声明的真实性负责。任何单位或者个人在政府采购活动中均不得要求残疾人福利性单位提供其他证明声明函内容的材料。中标、成交供应商为残疾人福利性单位的，采购人或者其委托的采购代理机构应当随中标、成交结果同时公告其《残疾人福利性单位声明函》，接受社会监督。供应商提供的《残疾人福利性单位声明函》与事实不符的，依照《政府采购法》第七十七条第一款的规定追究法律责任。"⟩
    methods := [.literal, .systematic]
    conclusion := "出具福利性单位声明函且不得另要证明"
    scopeNote := "仅剩判断：声明函是否与事实不符；招投标工程中141号第二条第三款指向政府采购法第77条、46号第20条第二款指向招标投标法，各有明文、各按各的；welfare_works_route_differs 只复述本项目三个定义的分支，不证明原文冲突；随结果公告见 Formal/Policy pubTime" }
  @RuleGauge.Deepen.Policy.welfareFalseRoute

@[legal_model] def ruleCK1909002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck1909" "财政部发展改革委生态环境部市场监管总局关于调整优化节能产品、环境标志产品政府采购执行机制的通知", "2019-04-01", 2, "第二部分"⟩,
      "二、依据品目清单和认证证书实施政府优先采购和强制采购。采购人拟采购的产品属于品目清单范围的，采购人及其委托的采购代理机构应当依据国家确定的认证机构出具的、处于有效期之内的节能产品、环境标志产品认证证书，对获得证书的产品实施政府优先采购或强制采购。"⟩
    methods := [.literal, .systematic]
    conclusion := "依清单和有效认证证书实施优先或强制采购"
    scopeNote := "仅剩判断：认证证书是否真实、出证机构是否为国家确定的认证机构" }
  @RuleGauge.Deepen.Policy.greenCertInForce

@[legal_model] def ruleCK1919002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck1919" "节能产品政府采购品目清单", "2019-04-01", 1, "附件注"⟩,
      "1.节能产品认证应依据相关国家标准的最新版本，依据国家标准中二级能效（水效）指标。2.上述产品中认证标准发生变更的，依据原认证标准获得的、仍在有效期内的认证证书可使用至2019年6月1日。3.以“★”标注的为政府强制采购产品。"⟩
    methods := [.literal, .systematic]
    conclusion := "星号品目为强制采购其余优先，依二级能效认证"
    scopeNote := "仅剩判断：产品归入哪一品目及名下哪一产品、证书是否依国家标准最新版本二级能效（水效）指标；清单按附件PDF文字层录入43个产品24个强制，表格错位需人工复核" }
  (
    @RuleGauge.Deepen.Policy.energyCertUsable,
    @RuleGauge.Deepen.Policy.energyList,
    @RuleGauge.Deepen.Policy.energyListing)

@[legal_model] def ruleCK1918002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck1918" "环境标志产品政府采购品目清单", "2019-04-01", 1, "附件注"⟩,
      "环境标志产品认证应依据相关标准的最新版本"⟩
    methods := [.literal, .systematic]
    conclusion := "环境标志清单无强制品目均为优先采购"
    scopeNote := "仅剩判断：产品归入哪一品目、证书是否依相关标准最新版本；清单按附件PDF文字层录入91个末级编码，需人工复核" }
  (
    @RuleGauge.Deepen.Policy.envList,
    @RuleGauge.Deepen.Policy.envListing)

@[legal_model] def ruleGB2534001 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gb2534" "国务院办公厅关于在政府采购中实施本国产品标准及相关政策的通知", "2026-01-01", 1, "第一部分"⟩,
      "一、本国产品标准本国产品应当符合以下条件：（一）在中国境内生产产品应当在中国境内生产，即在中华人民共和国关境内实现从原材料、组件到产品的属性改变。属性改变是指经过制造、加工或者组装等工序，产生完全不同于原材料、组件的新产品，并具有新的名称和特征（用途）。属性改变不包括以下细微操作：1.为确保产品在运输或者储存期间保持某种状态而进行的操作；2.为产品运输或者销售进行的包装或者展示；3.在产品或者其包装上粘贴或者印刷品牌、标志、标识以及其他用于区别的标记；4.简单的上漆、磨光和分装；5.其他不属于属性改变的情形。（二）在中国境内生产的组件成本占比达到规定比例产品在中国境内生产的组件成本占比应当达到规定比例，计算公式为：财政部会同有关行业主管部门，分产品确定在中国境内生产的组件成本占比应当达到的规定比例。在分产品的中国境内生产的组件成本占比相关要求实施前，符合本通知第一条第（一）项条件的产品在政府采购活动中视同本国产品。（三）特定产品的关键组件、关键工序符合相关要求对特定产品，在符合本通知第一条第（一）项和第（二）项条件的基础上，应当符合财政部会同有关行业主管部门确定的其关键组件、关键工序在中国境内生产、完成等要求。"⟩
    methods := [.literal, .systematic]
    conclusion := "本国产品三项条件：境内属性改变为必要条件；组件成本占比公式(境内组件成本/产品总成本≥规定比例)；分产品比例出台前满足第(一)项即视同；特定产品关键组件工序"
    scopeNote := "仅剩判断：是否产生具有新名称和特征（用途）的新产品及第5项其他不属于属性改变的情形、关键组件工序是否在境内生产完成；分产品规定比例与关键组件工序要求尚未出台（出台后按ProductRule输入，最早2029-01-01生效）" }
  (
    @RuleGauge.Deepen.Policy.OpKind.minor,
    @RuleGauge.Deepen.Policy.attributeChanged,
    @RuleGauge.Deepen.Policy.ProductRule.lawful,
    @RuleGauge.Deepen.Policy.ProductRule.binding,
    @RuleGauge.Deepen.Policy.requiredAt)

@[legal_model] def ruleGB2534003 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gb2534" "国务院办公厅关于在政府采购中实施本国产品标准及相关政策的通知", "2026-01-01", 3, "第三部分"⟩,
      "三、对本国产品的支持政策政府采购活动中既有本国产品又有非本国产品参与竞争的，依法对本国产品给予价格评审优惠，对本国产品的报价给予20%的价格扣除，用扣除后的价格参与评审。当采购项目或者采购包中含有多种产品，供应商为该采购项目或者采购包提供的符合本国产品标准的产品成本之和占该供应商提供的全部产品成本之和的比例达到80%以上时，依法对该供应商提供的全部产品给予价格评审优惠，即对该供应商提供的全部产品的总报价给予20%的价格扣除，用扣除后的价格参与评审。"⟩
    methods := [.literal, .systematic]
    conclusion := "混合竞争时对本国产品报价扣20%、无本国产品不扣、多产品成本80%以上对全部产品总报价扣、服务项目只扣其中本国货物部分、与小微叠加按原始报价相加"
    scopeNote := "仅剩判断：各产品是否属本国产品（见GB2534-001）、产品成本数据；有本国产品但成本未达80%时第二款未规定(第一款可读作逐项扣)，默认不扣除（律师清单第34条），Below80.undecided 记未规定；叠加口径依2026-01-21国库司答复(非规范性文件)" }
  (
    @RuleGauge.Deepen.Policy.DomQuote.offer,
    @RuleGauge.Deepen.Policy.DomQuote.goodsQuote,
    @RuleGauge.Deepen.Policy.DomQuote.total,
    @RuleGauge.Deepen.Policy.domesticProfile)

@[legal_model] def ruleGB2534004 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gb2534" "国务院办公厅关于在政府采购中实施本国产品标准及相关政策的通知", "2026-01-01", 4, "第四部分"⟩,
      "四、政策执行要求（一）产品在中国境内生产的组件成本核算规则。产品在中国境内生产的组件成本，按照《中国境内生产的组件成本核算基本规则》（见附件1）计算。（二）有关证明文件。采购人、采购代理机构应当在采购文件中明确要求供应商对其提供的产品出具《关于符合本国产品标准的声明函》（样式见附件2，以下简称《声明函》）或财政部会同有关部门规定的有关证明文件。出具符合要求的《声明函》或有关证明文件的，该产品视为本国产品，采购人、采购代理机构不得再要求供应商提供其他证明材料。供应商提供虚假《声明函》、虚假证明文件谋取中标、成交的，依照《中华人民共和国政府采购法》等法律法规规定追究相应责任。采购人、采购代理机构应当随中标、成交结果同时公告中标、成交供应商提供的《声明函》或有关证明文件。（三）平等对待各类经营主体。国有企业、民营企业、外资企业等各类经营主体平等享受对本国产品的政府采购支持政策。采购人、采购代理机构在政府采购信息发布、供应商资格条件确定和资格审查、评审标准等方面，要对各类经营主体一视同仁、平等对待，切实保障各类经营主体公平竞争。各地区、各部门要加强统筹协调，不得出台违反本通知规定的政策措施，在政府采购活动中不得指定品牌或者限制品牌注册地、所有者，不得以所有制形式、组织形式、股权结构、投资者国别以及其他不合理条件对供应商实行差别待遇或者歧视待遇。"⟩
    methods := [.literal, .systematic]
    conclusion := "成本核算、声明函、平等对待与国际条约"
    scopeNote := "仅剩判断：某条件是否属“其他不合理条件”、国际条约协定是否另有规定及其内容；判断是否混合竞争按产品实际属性不看声明函(另一读法competingDeclared结论不同)" }
  (
    @RuleGauge.Deepen.Policy.domClauseVerdict,
    @RuleGauge.Deepen.Policy.domClausesOK,
    @RuleGauge.Deepen.Policy.treatyApplied)

@[legal_model] def ruleGB2534005 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gb2534" "国务院办公厅关于在政府采购中实施本国产品标准及相关政策的通知", "2026-01-01", 5, "第五部分"⟩,
      "五、争议处理财政部门在政府采购投诉处理、监督检查中，对涉及本国产品标准争议事项的处理，按照政府采购相关法律法规规定等执行，必要时由有关部门或者专业机构对相关事项予以核实。"⟩
    methods := [.literal, .systematic]
    conclusion := "投诉监督检查中组装类凭合同记录、原材料直接制造类凭包装厂址证明境内生产；关键组件争议按同一原产地规则、关键工序争议凭记录；占比争议凭会计数据按附件1规则认定；举证不足不享受本国产品优惠"
    scopeNote := "仅剩判断：证明材料能否证明境内生产、关键工序记录是否充分、财政部门按会计数据的认定、是否影响采购结果及其处理；保密义务无可计算的触发或后果" }
  (
    @RuleGauge.Deepen.Policy.keepsDomestic2,
    @RuleGauge.Deepen.Policy.afterShareDispute)

@[legal_model] def ruleGB2534007 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gb2534" "国务院办公厅关于在政府采购中实施本国产品标准及相关政策的通知", "2026-01-01", 1, "附件1"⟩,
      "附件1中国境内生产的组件成本核算基本规则产品在中国境内生产的组件成本，一般按照其二级组件的相关成本进行核算。按照产品的一级组件进行成本核算能够满足中国境内生产的组件成本判定需求的，可以按照一级组件的相关成本进行核算。一、产品的一级组件是指直接组成产品的组件。产品的二级组件是指直接组成产品一级组件的组件。一级组件不可分解的，视同二级组件。二、二级组件在中国境内生产的，其全部成本计入中国境内生产的组件成本；二级组件不在中国境内生产的，其成本不计入中国境内生产的组件成本。"⟩
    methods := [.literal, .systematic]
    conclusion := "按二级组件核算，境内生产的组件全额计入、境外的不计；产品级80%测试按产品成本另算，与组件占比是两层口径"
    scopeNote := "仅剩判断：按一级组件核算是否“能够满足判定需求”（level_choice_both_ways 表明这一选择可升可降）、产品总成本与组件成本的会计数据；第四条另行规定尚未出台" }
  (
    @RuleGauge.Deepen.Policy.Level1.asLevel2,
    @RuleGauge.Deepen.Policy.level2Domestic,
    @RuleGauge.Deepen.Policy.level1Domestic,
    @RuleGauge.Deepen.Policy.levelDomestic)

@[legal_model] def ruleGB2534008 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gb2534" "国务院办公厅关于在政府采购中实施本国产品标准及相关政策的通知", "2026-01-01", 2, "附件2"⟩,
      "附件2关于符合本国产品标准的声明函本公司（单位）郑重声明，根据《国务院办公厅关于在政府采购中实施本国产品标准及相关政策的通知》（国办发〔2025〕34号）的规定，本公司（单位）提供的以下产品属于本国产品。具体情况如下：1.（产品名称1）1，生产厂为（厂名）2，厂址为（生产厂址）。（产品名称1）的中国境内生产的组件成本占比≥（规定比例）3。（产品名称1）的（关键组件）4在中国境内生产。（产品名称1）的（关键工序）5在中国境内完成。"⟩
    methods := [.literal, .systematic]
    conclusion := "声明函须填生产厂；规定比例、关键组件、关键工序各在本栏要求实施前可空，实施后须填"
    scopeNote := "仅剩判断：声明内容是否真实、厂名厂址是否与营业执照一致" }
  (
    @RuleGauge.Deepen.Policy.declLineOK,
    @RuleGauge.Deepen.Policy.domDeclOK)

end RuleGauge.Sources.Deepen.Policy
