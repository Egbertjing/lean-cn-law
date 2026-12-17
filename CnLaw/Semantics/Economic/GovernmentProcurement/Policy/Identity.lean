-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Fulfil.SME

/-!
Who may claim the small/micro price channel, and through which route.
Every identity is an externally established mark (declaration, certificate,
classification by the industry named in the solicitation). This module only
combines the marks.

Sources (official text, see data/government_procurement/coverage.csv):
* 财库〔2020〕46号 第2、4、8、9、11条
* 财库〔2014〕68号 第一、二条（监狱企业）
* 财库〔2017〕141号 第一至三条（残疾人福利性单位）
-/
namespace RuleGauge.Policy

open RuleGauge.Fulfil (Size smallOrMicro)

/-- 68号第一条：司法部认定、全部产权属于所列监狱/戒毒管理机关或单位，
    且提供省级以上监狱管理局、戒毒管理局出具的证明文件。三项都是外部认定。 -/
@[legal_model] def prisonEnterprise (recognised whollyOwned certificate : Bool) : Bool :=
  recognised && whollyOwned && certificate

/-- 141号第一条第一款（一）至（五）项。`placed` 为安置的残疾人人数，
    `staff` 为在职职工人数（第一条第二款口径）。(一) 比例不低于25%（含）
    且不少于10人（含）；(二) 逐人一年以上合同或服务协议；(三) 逐人按月足额
    缴纳五项社保；(四) 经金融机构按月支付不低于当地最低工资；(五) 提供本单位
    制造的货物、承担的工程或者服务，或者提供其他残疾人福利性单位制造的货物
    （只限货物，且不包括使用非残疾人福利性单位注册商标的货物）。(二)至(五)为
    外部认定。 -/
@[legal_model] def welfareUnit (placed staff : Nat) (contracts insurance wages ownProduct : Bool) : Bool :=
  decide (10 ≤ placed ∧ 25 * staff ≤ 100 * placed) &&
    contracts && insurance && wages && ownProduct

theorem welfare_headcount (p s : Nat) (c i w o : Bool)
    (h : welfareUnit p s c i w o = true) : 10 ≤ p ∧ s ≤ 4 * p := by
  simp only [welfareUnit, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- Both limbs of 141号第一条（一） bind independently. -/
theorem welfare_boundary :
    welfareUnit 10 40 true true true true = true ∧
    welfareUnit 10 41 true true true true = false ∧
    welfareUnit 9 36 true true true true = false := by decide

/-- External marks of one enterprise. `size` is the classification under the
    industry named by the solicitation (46号第2条、第12条第六项); a qualifying
    individual business is classified the same way (第2条第二句).
    `domestic` is the first limb of 第2条, "在中华人民共和国境内依法设立"
    (external). Its default `true` only spares the many constructions below that
    describe domestic firms from repeating it; it is NOT a finding: a firm set up
    abroad, or one whose establishment is unproven, must be built with
    `domestic := false`.
    `excluded` is the proviso of 第2条: same responsible person as, or a direct
    holding or management relation with, a large enterprise. -/
@[legal_model] structure Marks where
  size : Size
  excluded : Bool := false
  prison : Bool := false
  welfare : Bool := false
  domestic : Bool := true
  deriving DecidableEq, Repr

/-- 46号第2条：境内依法设立的小型、微型企业，且不落入但书。 -/
-- 已修正：补上第2条"在中华人民共和国境内依法设立"一项（`domestic`），原先只看划型与但书。
@[legal_model] def Marks.smallMicro (m : Marks) : Bool := smallOrMicro m.size && m.domestic && !m.excluded

/-- 第2条第一项是必要条件：境外设立的小微企业不是本办法所称小微企业。 -/
theorem smallMicro_needs_domestic (m : Marks) (h : m.smallMicro = true) : m.domestic = true := by
  simp only [Marks.smallMicro, Bool.and_eq_true] at h
  exact h.1.2

/-- Reverse check: a small firm set up abroad was small/micro under the old
    definition (size and proviso only); it is not now. -/
theorem foreign_small_not_smallMicro :
    Marks.smallMicro { size := .small } = true ∧
    Marks.smallMicro { size := .small, domestic := false } = false := by decide

/-- 68号第二条、141号第三条第一句：监狱企业、残疾人福利性单位视同小型、微型企业。 -/
@[legal_model] def Marks.deemed (m : Marks) : Bool := m.smallMicro || m.prison || m.welfare

/-- Papers a supplier files. 46号第11条：未出具《中小企业声明函》不得享受；
    68号第一条：监狱企业证明文件；141号第二条：《残疾人福利性单位声明函》。 -/
@[legal_model] structure Papers where
  smeDeclaration : Bool := false
  prisonCertificate : Bool := false
  welfareDeclaration : Bool := false
  deriving DecidableEq, Repr

@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive Basis where | smallMicro | prison | welfare
  deriving DecidableEq, Repr

/-- Each route that is established on its own papers. -/
@[legal_model] def bases (m : Marks) (p : Papers) : List Basis :=
  (if m.smallMicro && p.smeDeclaration then [.smallMicro] else []) ++
  (if m.prison && p.prisonCertificate then [.prison] else []) ++
  (if m.welfare && p.welfareDeclaration then [.welfare] else [])

/-- One conclusion, "treated as small/micro", however many routes support it.
    The routes are grounds for the same policy, not separate policies. -/
@[legal_model] def entitled (m : Marks) (p : Papers) : Bool := !(bases m p).isEmpty

theorem entitled_deemed (m : Marks) (p : Papers) (h : entitled m p = true) :
    m.deemed = true := by
  cases a : m.smallMicro <;> cases b : m.prison <;> cases c : m.welfare <;>
    simp_all [entitled, bases, Marks.deemed]

/-- 141号第三条末句明文规定的不重复享受只覆盖"福利性单位且属小微企业"。 -/
@[legal_model] def explicitNoRepeat (m : Marks) : Bool := m.welfare && m.smallMicro

/-- Gap: 68号 has no counterpart of 141号第三条末句. A prison enterprise that is
    itself small holds two complete routes, yet no text expressly forbids
    claiming both. The model grants one treatment anyway (see `Stack`). -/
theorem prison_overlap_silent :
    let m : Marks := { size := .small, prison := true }
    let p : Papers := { smeDeclaration := true, prisonCertificate := true }
    explicitNoRepeat m = false ∧ (bases m p).length = 2 ∧ entitled m p = true := by
  decide

/-- Supply tier of one item for the 46号 tests, deeming and proviso applied. -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Tier where | smallMicro | medium | large
  deriving DecidableEq, Repr

/-- 46号第2条 applies the 境内依法设立 limb to the medium tier as well
    ("中型企业、小型企业和微型企业"). -/
@[legal_model] def Marks.tier (m : Marks) : Tier :=
  if m.deemed then .smallMicro
  else if m.size == .medium && m.domestic && !m.excluded then .medium
  else .large

/-- A foreign-established medium firm supplies as large (it is no SME at all);
    a foreign small firm too, unless deemed via 68号/141号. -/
theorem foreign_tier_large :
    Marks.tier { size := .medium, domestic := false } = .large ∧
    Marks.tier { size := .small, domestic := false } = .large ∧
    Marks.tier { size := .medium } = .medium := by decide

/-- Multiple identities never produce a better tier than one. -/
theorem tier_saturates (m : Marks) (h : m.deemed = true) :
    m.tier = ({ size := .micro } : Marks).tier := by
  show (if m.deemed then _ else _) = _
  rw [ite_eq_left h]
  rfl

/-- 46号第4条第一款：一个标的或一个成员承担部分。`link` records the item test:
    goods made by the enterprise under its own trade name or mark (一),
    works built by it (二), services by its contracted employees (三).
    Without the link the item counts as large-supplied, whatever the bidder's
    own size (a small dealer of large-made goods gains nothing).
    `amount` is the contract amount fixed in the joint or subcontract agreement.
    `related` is the control/management relation of 第8条末句 and 第9条第二款. -/
@[legal_model] structure Item where
  maker : Marks
  link : Bool := true
  amount : Nat := 0
  related : Bool := false
  deriving DecidableEq, Repr

@[legal_model] def Item.tier (i : Item) : Tier := if i.link then i.maker.tier else .large

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Form where | solo | joint | sub
  deriving DecidableEq, Repr

/-- One offer. `declared`: 46号第11条 declaration (or the 68/141 papers) filed.
    `accepted`: the solicitation accepts consortia or allows subcontracting
    (第9条第二款、第12条第二项). `agreement`: 联合协议或分包意向协议 exists. -/
@[legal_model] structure Offer where
  form : Form
  parts : List Item
  declared : Bool
  accepted : Bool := false
  agreement : Bool := false
  deriving DecidableEq, Repr

@[legal_model] def Offer.total (o : Offer) : Nat := (o.parts.map (·.amount)).sum

@[legal_model] def Offer.smallShare (o : Offer) : Nat :=
  ((o.parts.filter (fun i => i.tier == .smallMicro)).map (·.amount)).sum

/-- 第4条第一款、第二款及第三款后句：every item (or every member) small/micro
    supplied. The consortium is then treated as small/micro. -/
@[legal_model] def Offer.allSmall (o : Offer) : Bool :=
  !o.parts.isEmpty && o.parts.all (fun i => i.tier == .smallMicro)

/-- 46号第9条第二款 "大中型企业" side of the offer, judged by the member's own size
    (`maker.tier`, deeming and proviso applied), not by what it supplies.
    * `.joint`: "大中型企业与小微企业组成联合体" — at least one member is not small/micro.
    * `.sub`: "允许大中型企业向一家或者多家小微企业分包" — the bidder itself, who
      subcontracts, is not small/micro. Convention: for `.sub` the HEAD of `parts`
      is the bidder (总包方) and the rest are its subcontractors; an empty list has
      no bidder. A small/micro bidder subcontracting to a large firm is outside
      第9条第二款 (and is the upward subcontracting 第12条（四） forbids after award).
    `Tier.large` also covers firms that are no SME for other reasons (set up abroad,
    caught by the 第2条 proviso); whether such a firm is a "大中型企业" is not
    separately tested.
    已修正（review3 r4 问题1）：原先只看"有一块供货不是小微"，小微企业向大企业分包、
    两家小微企业一家转售大企业货物，都错拿联合档。 -/
@[legal_model] def Offer.bigSide (o : Offer) : Bool :=
  match o.form with
  | .sub => match o.parts.head? with
    | some p => p.maker.tier != .smallMicro
    | none => false
  | _ => o.parts.any (fun i => i.maker.tier != .smallMicro)

/-- 第9条第二款：large or medium firm with small/micro firms (`bigSide`);
    agreement states the small/micro contract amount at 30% or more of the
    total; no control or management relation on the small/micro side. The
    small/micro share is the amount they themselves make, build or serve
    (第4条 test applied per part). -/
@[legal_model] def Offer.partnerOK (o : Offer) : Bool :=
  o.form != .solo && o.accepted && o.agreement && o.bigSide &&
  o.parts.any (fun i => i.tier != .smallMicro) &&
  o.parts.any (fun i => i.tier == .smallMicro) &&
  o.parts.all (fun i => i.tier != .smallMicro || !i.related) &&
  decide (0 < o.total ∧ 30 * o.total ≤ 100 * o.smallShare)

@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Channel where | none | full | partner
  deriving DecidableEq, Repr

/-- Which band of 第9条 applies. At most one: full for all-small/micro supply,
    partner for the mixed consortium or subcontract, nothing otherwise. -/
@[legal_model] def channel (o : Offer) : Channel :=
  if !o.declared then .none
  else if o.allSmall then .full
  else if o.partnerOK then .partner
  else .none

theorem full_partner_exclusive (o : Offer) :
    ¬ (o.allSmall = true ∧ o.partnerOK = true) := by
  rintro ⟨a, p⟩
  have hall : ∀ i ∈ o.parts, i.tier = .smallMicro := by
    simp only [Offer.allSmall, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at a
    exact a.2
  have hany : o.parts.any (fun i => i.tier != .smallMicro) = true := by
    cases h : o.parts.any (fun i => i.tier != .smallMicro) <;> simp_all [Offer.partnerOK]
  obtain ⟨i, hi, ne⟩ := List.any_eq_true.mp hany
  simp_all

/-- A solo bidder whose supply is not entirely small/micro (a medium- or
    large-made item, 第4条第二款 and the 46号 Q&A) gets no price channel. -/
theorem solo_mixed_none (o : Offer) (hs : o.form = .solo)
    (i : Item) (hi : i ∈ o.parts) (ht : i.tier ≠ .smallMicro) :
    channel o = .none := by
  have na : o.allSmall = false := by
    cases e : o.allSmall with
    | false => rfl
    | true =>
      simp only [Offer.allSmall, Bool.and_eq_true, List.all_eq_true] at e
      exact absurd (by simpa using e.2 i hi) ht
  have np : o.partnerOK = false := by simp [Offer.partnerOK, hs]
  unfold channel
  split <;> simp_all

@[legal_model] def soloOffer (m : Marks) (p : Papers) (amount : Nat) : Offer :=
  { form := .solo, parts := [{ maker := m, amount := amount }], declared := entitled m p }

/-- For a self-supplying bidder the full channel is exactly the identity
    conclusion, independent of how many routes support it. -/
theorem solo_full_iff (m : Marks) (p : Papers) (a : Nat) :
    channel (soloOffer m p a) = .full ↔ entitled m p = true := by
  constructor
  · intro h
    cases e : entitled m p
    · simp [channel, soloOffer, e] at h
    · rfl
  · intro h
    have d := entitled_deemed m p h
    simp [channel, soloOffer, h, Offer.allSmall, Item.tier, Marks.tier, d]

/-- The 30% test of 第9条第二款 on a two-party offer, stated arithmetically.
    The deduction itself is not proportional to the share (see `Stack`). -/
theorem share_threshold (big small : Nat) (b : Marks) (s : Marks)
    (hb : b.tier = .large) (hs : s.tier = .smallMicro) :
    (Offer.partnerOK
      { form := .joint, declared := true, accepted := true, agreement := true,
        parts := [{ maker := b, amount := big }, { maker := s, amount := small }] }) = true ↔
      0 < big + small ∧ 30 * big ≤ 70 * small := by
  simp [Offer.partnerOK, Offer.bigSide, Offer.total, Offer.smallShare, Item.tier, hb, hs]
  omega

/-- 第4条第二款 literally denies all 46号 support when goods are partly
    SME-made and partly large-made. -/
@[legal_model] def literalGoodsBar (o : Offer) : Bool :=
  o.parts.any (fun i => i.tier != .large) && o.parts.any (fun i => i.tier == .large)

/-- Wording only, not an open conflict: read word by word, 第4条第二款 ("既有中小企业
    制造货物，也有大型企业制造货物的，不享受") would catch a goods consortium of a
    large and a small manufacturer that 第9条第二款 expressly rewards. 第9条第二款 is
    the specific rule for exactly this offer, and the 2021-02-20 财政部政策问答
    (六.4, 四.4; cited from the project's earlier review, original not re-read in
    this round) answers it the same way; the lawyer checklist lists the point as
    resolved. The model follows 第9条第二款; `literalGoodsBar` only records the
    word-by-word reading. -/
theorem goods_joint_tension :
    let o : Offer :=
      { form := .joint, declared := true, accepted := true, agreement := true,
        parts := [{ maker := { size := .large }, amount := 60 },
        { maker := { size := .small }, amount := 40 }] }
    literalGoodsBar o = true ∧ channel o = .partner := by
  decide

/-- Medium + small is "大中型与小微" too, so it reaches the partner band,
    not the full band (only all-small/micro consortia are 视同小微). -/
theorem medium_small_partner :
    let o : Offer :=
      { form := .joint, declared := true, accepted := true, agreement := true,
        parts := [{ maker := { size := .medium }, amount := 70 },
        { maker := { size := .micro }, amount := 30 }] }
    channel o = .partner ∧ channel { o with parts := o.parts.take 1 } = .none := by
  decide

/-- A related small partner (第9条第二款末句) defeats the partner channel even at
    100% small/micro share of the agreed amount. -/
theorem related_partner_none :
    let o : Offer :=
      { form := .sub, declared := true, accepted := true, agreement := true,
        parts := [{ maker := { size := .large }, amount := 0 },
        { maker := { size := .small }, amount := 50, related := true }] }
    channel o = .none := by
  decide

/-- 第9条第二款 needs a large or medium enterprise in the offer: whenever the
    partner test passes, some member is not small/micro by its own size. -/
theorem partner_needs_big_member (o : Offer) (h : o.partnerOK = true) :
    ∃ i ∈ o.parts, i.maker.tier ≠ .smallMicro := by
  have hb : o.bigSide = true := by cases e : o.bigSide <;> simp_all [Offer.partnerOK]
  unfold Offer.bigSide at hb
  split at hb
  · split at hb
    · rename_i p hp
      refine ⟨p, ?_, by simpa using hb⟩
      cases e : o.parts with
      | nil => simp [e] at hp
      | cons q t => simp [e] at hp; simp [hp]
    · cases hb
  · obtain ⟨i, hi, ne⟩ := List.any_eq_true.mp hb
    exact ⟨i, hi, by simpa using ne⟩

/-- For a subcontract offer the large or medium firm must be the bidder (the head
    of `parts`), the party that subcontracts. -/
theorem sub_needs_big_bidder (o : Offer) (hs : o.form = .sub) (h : o.partnerOK = true) :
    ∃ p rest, o.parts = p :: rest ∧ p.maker.tier ≠ .smallMicro := by
  have hb : o.bigSide = true := by cases e : o.bigSide <;> simp_all [Offer.partnerOK]
  simp only [Offer.bigSide, hs] at hb
  cases e : o.parts with
  | nil => simp [e] at hb
  | cons p rest => exact ⟨p, rest, rfl, by simpa [e] using hb⟩

/-- Reverse check of review3 r4 问题1 (upward subcontracting). A small firm bids and
    subcontracts 30% to a large firm: the old test ("some part not small/micro,
    some part small/micro") passed and gave the partner band; now nothing, the
    same as the solo offer with the same supply. With the roles reversed (the large
    firm bids and subcontracts 70% to the small one) the partner band remains. -/
theorem upward_sub_none :
    let o : Offer :=
      { form := .sub, declared := true, accepted := true, agreement := true,
        parts := [{ maker := { size := .small }, amount := 70 },
          { maker := { size := .large }, amount := 30 }] }
    (o.parts.any (fun i => i.tier != .smallMicro) &&
      o.parts.any (fun i => i.tier == .smallMicro)) = true ∧
    channel o = .none ∧ channel { o with form := .solo } = .none ∧
    channel { o with parts := o.parts.reverse } = .partner := by
  decide

/-- Reverse check of review3 r4 问题1 (no large or medium member). Two small firms
    form a consortium, one reselling large-made goods (`link := false`): no
    "大中型企业" is in it, so 第9条第二款 does not apply, and the mixed goods fall
    under 第4条第二款. Old test: partner band; now nothing. -/
theorem small_joint_resale_none :
    let o : Offer :=
      { form := .joint, declared := true, accepted := true, agreement := true,
        parts := [{ maker := { size := .small }, amount := 60 },
          { maker := { size := .micro }, link := false, amount := 40 }] }
    (o.parts.any (fun i => i.tier != .smallMicro) &&
      o.parts.any (fun i => i.tier == .smallMicro)) = true ∧
    o.bigSide = false ∧ channel o = .none := by
  decide

/-- Missing declaration (46号第11条) closes every channel. -/
theorem undeclared_none (o : Offer) (h : o.declared = false) : channel o = .none := by
  simp [channel, h]

end RuleGauge.Policy

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Policy.Identity

@[legal_model] def ruleCK1468001 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck1468" "财政部司法部关于政府采购支持监狱企业发展有关问题的通知", "2014-06-10", 1, "第一部分"⟩,
      "一、监狱企业是指由司法部认定的为罪犯、戒毒人员提供生产项目和劳动对象，且全部产权属于司法部监狱管理局、戒毒管理局、直属煤矿管理局，各省、自治区、直辖市监狱管理局、戒毒管理局，各地(设区的市)监狱、强制隔离戒毒所、戒毒康复所，以及新疆生产建设兵团监狱管理局、戒毒管理局的企业。监狱企业参加政府采购活动时，应当提供由省级以上监狱管理局、戒毒管理局(含新疆生产建设兵团)出具的属于监狱企业的证明文件。"⟩
    methods := [.literal, .systematic]
    conclusion := "全部产权属于所列监狱戒毒管理机关或单位(任何其他持股即不符)，证明文件须省级以上监狱/戒毒管理局(含兵团)出具，地市监狱可为产权人但不能出证"
    scopeNote := "仅剩判断：是否由司法部认定、是否为罪犯戒毒人员提供生产项目和劳动对象；多个所列单位共有产权按符合处理（原文“全部产权属于”未明共有）" }
  @RuleGauge.Policy.prisonEnterprise

@[legal_model] def ruleCK17141001 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck17141" "关于促进残疾人就业政府采购政策的通知", "2017-10-01", 1, "第一部分"⟩,
      "一、享受政府采购支持政策的残疾人福利性单位应当同时满足以下条件：（一）安置的残疾人占本单位在职职工人数的比例不低于25%（含25%），并且安置的残疾人人数不少于10人（含10人）；（二）依法与安置的每位残疾人签订了一年以上（含一年）的劳动合同或服务协议；（三）为安置的每位残疾人按月足额缴纳了基本养老保险、基本医疗保险、失业保险、工伤保险和生育保险等社会保险费；（四）通过银行等金融机构向安置的每位残疾人，按月支付了不低于单位所在区县适用的经省级人民政府批准的月最低工资标准的工资；（五）提供本单位制造的货物、承担的工程或者服务（以下简称产品），或者提供其他残疾人福利性单位制造的货物（不包括使用非残疾人福利性单位注册商标的货物）。前款所称残疾人是指法定劳动年龄内，持有《中华人民共和国残疾人证》或者《中华人民共和国残疾军人证（1至8级）》的自然人，包括具有劳动条件和劳动意愿的精神残疾人。在职职工人数是指与残疾人福利性单位建立劳动关系并依法签订劳动合同或者服务协议的雇员人数。"⟩
    methods := [.literal, .systematic]
    conclusion := "福利性单位五项条件含25%且不少于10人；第(五)项他单位产品只限福利性单位制造的货物且排除非福利性单位注册商标"
    scopeNote := "仅剩判断：是否在法定劳动年龄内（退休年龄由他法规定）、证件真伪、精神残疾人是否具有劳动条件和劳动意愿、合同社保工资记录是否属实、地方月最低工资标准数额（作输入）、产品是否本单位制造" }
  @RuleGauge.Policy.welfareUnit

@[legal_model] def ruleCK2046002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 2, "条文"⟩,
      "本办法所称中小企业，是指在中华人民共和国境内依法设立，依据国务院批准的中小企业划分标准确定的中型企业、小型企业和微型企业，但与大企业的负责人为同一人，或者与大企业存在直接控股、管理关系的除外。符合中小企业划分标准的个体工商户，在政府采购活动中视同中小企业。"⟩
    methods := [.literal, .systematic]
    conclusion := "境内依法设立的中小微划型（300号十六类行业从业人员、营业收入、资产总额门槛及“或”“且”组合）与但书排除及个体工商户同等划型"
    scopeNote := "仅剩判断：是否境内依法设立、与大企业负责人是否同一人、是否存在直接控股或管理关系、所属行业（采购文件明确的行业；300号第六条本规定以外行业参照划型时套用哪一行）、从业人员营业收入资产总额数据的真实性（300号第五条以统计部门数据为依据）；门槛按工信部联企业〔2011〕300号第四条（一）至（十六）编码 https://www.miit.gov.cn/zwgk/zcwj/wjfb/tz/art/2011/art_b46ab2e9d8484bbd9bea0f2dd1b7761a.html （与国务院公报2012年第2号 https://www.gov.cn/gongbao/content/2012/content_2041870.htm 核对一致）；2021年4月修订征求意见稿未见正式印发，不采用" }
  (
    @RuleGauge.Policy.Marks.smallMicro,
    @RuleGauge.Policy.Marks.tier)

@[legal_model] def ruleCK1468002 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck1468" "财政部司法部关于政府采购支持监狱企业发展有关问题的通知", "2014-06-10", 2, "第二部分"⟩,
      "二、在政府采购活动中，监狱企业视同小型、微型企业，享受预留份额、评审中价格扣除等政府采购促进中小企业发展的政府采购政策。向监狱企业采购的金额，计入面向中小企业采购的统计数据。"⟩
    methods := [.literal, .systematic]
    conclusion := "监狱企业视同小微享受价格扣除；模型只扣一次(类推141号第三条)；采购金额计入面向中小企业统计且一份合同只计一次"
    scopeNote := "仅剩判断：是否属监狱企业（见CK1468-001）；68号本条没有不重复享受的规定(141号有)，模型只扣一次(prison_overlap_silent)"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck17141" "关于促进残疾人就业政府采购政策的通知", "2017-10-01", 3, "第三部分"⟩,
      "三、在政府采购活动中，残疾人福利性单位视同小型、微型企业，享受预留份额、评审中价格扣除等促进中小企业发展的政府采购政策。向残疾人福利性单位采购的金额，计入面向中小企业采购的统计数据。残疾人福利性单位属于小型、微型企业的，不重复享受政策。"⟩, .companionNorm, "视同小微享受价格扣除且属小微的不重复享受；采购金额计入面向中小企业统计且一份合同只计一次"⟩,
      ⟨⟨⟨.pending "procurement-ck17141" "关于促进残疾人就业政府采购政策的通知", "2017-10-01", 2, "第二部分"⟩,
      "二、符合条件的残疾人福利性单位在参加政府采购活动时，应当提供本通知规定的《残疾人福利性单位声明函》（见附件），并对声明的真实性负责。任何单位或者个人在政府采购活动中均不得要求残疾人福利性单位提供其他证明声明函内容的材料。中标、成交供应商为残疾人福利性单位的，采购人或者其委托的采购代理机构应当随中标、成交结果同时公告其《残疾人福利性单位声明函》，接受社会监督。供应商提供的《残疾人福利性单位声明函》与事实不符的，依照《政府采购法》第七十七条第一款的规定追究法律责任。"⟩, .companionNorm, "出具福利性单位声明函且不得另要证明"⟩,
      ⟨⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 11, "条文"⟩,
      "中小企业参加政府采购活动，应当出具本办法规定的《中小企业声明函》（附1），否则不得享受相关中小企业扶持政策。任何单位和个人不得要求供应商提供《中小企业声明函》之外的中小企业身份证明文件。"⟩, .companionNorm, "未出具声明函不得享受且不得另要身份证明"⟩] }
  (
    @RuleGauge.Policy.Marks.deemed,
    @RuleGauge.Policy.bases,
    @RuleGauge.Policy.entitled)

@[legal_model] def ruleCK17141003 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck17141" "关于促进残疾人就业政府采购政策的通知", "2017-10-01", 3, "第三部分"⟩,
      "三、在政府采购活动中，残疾人福利性单位视同小型、微型企业，享受预留份额、评审中价格扣除等促进中小企业发展的政府采购政策。向残疾人福利性单位采购的金额，计入面向中小企业采购的统计数据。残疾人福利性单位属于小型、微型企业的，不重复享受政策。"⟩
    methods := [.literal, .systematic]
    conclusion := "视同小微享受价格扣除且属小微的不重复享受；采购金额计入面向中小企业统计且一份合同只计一次"
    scopeNote := "仅剩判断：残疾人福利性单位是否同时属小型微型企业（划型）；财政部2021问答称与46号衔接措施仍在研究" }
  (
    @RuleGauge.Policy.explicitNoRepeat,
    @RuleGauge.Policy.soloOffer)

@[legal_model] def ruleCK2046004 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 4, "条文"⟩,
      "在政府采购活动中，供应商提供的货物、工程或者服务符合下列情形的，享受本办法规定的中小企业扶持政策：（一）在货物采购项目中，货物由中小企业制造，即货物由中小企业生产且使用该中小企业商号或者注册商标；（二）在工程采购项目中，工程由中小企业承建，即工程施工单位为中小企业；（三）在服务采购项目中，服务由中小企业承接，即提供服务的人员为中小企业依照《中华人民共和国劳动合同法》订立劳动合同的从业人员。在货物采购项目中，供应商提供的货物既有中小企业制造货物，也有大型企业制造货物的，不享受本办法规定的中小企业扶持政策。以联合体形式参加政府采购活动，联合体各方均为中小企业的，联合体视同中小企业。其中，联合体各方均为小微企业的，联合体视同小微企业。"⟩
    methods := [.literal, .systematic]
    conclusion := "货物看制造工程看施工服务看劳动合同人员；混供不享受；全小微联合体视同小微"
    scopeNote := "仅剩判断：货物是否由该企业生产并使用其商号或注册商标、工程施工单位是否为该企业、服务人员是否为其依劳动合同法订立劳动合同的从业人员；第二款字面（混供不享受）与第9条第二款在大企业+小微企业货物联合体上的张力已由财政部2021-02-20政策问答按第9条解决，模型按第9条处理，literalGoodsBar 只记字面读法(goods_joint_tension)；附1声明函列明“含联合体中的中小企业、签订分包意向协议的中小企业”，由小微成员就自己那一份签，不挡联合档(partner_ignores_form_wording)；formDeclarable 是本项目对“全部”的整份报价读法，只用于预留包准入"
    supporting := [
      ⟨⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 9, "条文"⟩,
      "对于经主管预算单位统筹后未预留份额专门面向中小企业采购的采购项目，以及预留份额项目中的非预留部分采购包，采购人、采购代理机构应当对符合本办法规定的小微企业报价给予6%—10%（工程项目为3%—5%）的扣除，用扣除后的价格参加评审。适用招标投标法的政府采购工程建设项目，采用综合评估法但未采用低价优先法计算价格分的，评标时应当在采用原报价进行评分的基础上增加其价格得分的3%—5%作为其价格分。接受大中型企业与小微企业组成联合体或者允许大中型企业向一家或者多家小微企业分包的采购项目，对于联合协议或者分包意向协议约定小微企业的合同份额占到合同总金额30%以上的，采购人、采购代理机构应当对联合体或者大中型企业的报价给予2%-3%（工程项目为1%—2%）的扣除，用扣除后的价格参加评审。适用招标投标法的政府采购工程建设项目，采用综合评估法但未采用低价优先法计算价格分的，评标时应当在采用原报价进行评分的基础上增加其价格得分的1%—2%作为其价格分。组成联合体或者接受分包的小微企业与联合体内其他企业、分包企业之间存在直接控股、管理关系的，不享受价格扣除优惠政策。价格扣除比例或者价格分加分比例对小型企业和微型企业同等对待，不作区分。具体采购项目的价格扣除比例或者价格分加分比例，由采购人根据采购标的相关行业平均利润率、市场竞争状况等，在本办法规定的幅度内确定。"⟩, .relatedProvision, "非预留价格扣除两档、联合档须有大中型企业一方（联合体有大中型成员；分包须由大中型企业作为投标人向小微企业分包，小微企业向上分包或全小微成员联合体不得联合档）、联合体分包30%份额门槛、控股管理排除、小型微型同等(第三款)、采购人在幅度内定比例、扣后价只用于评审；2021-01-01施行日前公告的不适用"⟩] }
  (
    @RuleGauge.Policy.Item.tier,
    @RuleGauge.Policy.Offer.allSmall,
    @RuleGauge.Policy.channel,
    @RuleGauge.Policy.literalGoodsBar)

@[legal_model] def ruleCK2046009 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-ck2046" "政府采购促进中小企业发展管理办法", "2021-01-01", 9, "条文"⟩,
      "对于经主管预算单位统筹后未预留份额专门面向中小企业采购的采购项目，以及预留份额项目中的非预留部分采购包，采购人、采购代理机构应当对符合本办法规定的小微企业报价给予6%—10%（工程项目为3%—5%）的扣除，用扣除后的价格参加评审。适用招标投标法的政府采购工程建设项目，采用综合评估法但未采用低价优先法计算价格分的，评标时应当在采用原报价进行评分的基础上增加其价格得分的3%—5%作为其价格分。接受大中型企业与小微企业组成联合体或者允许大中型企业向一家或者多家小微企业分包的采购项目，对于联合协议或者分包意向协议约定小微企业的合同份额占到合同总金额30%以上的，采购人、采购代理机构应当对联合体或者大中型企业的报价给予2%-3%（工程项目为1%—2%）的扣除，用扣除后的价格参加评审。适用招标投标法的政府采购工程建设项目，采用综合评估法但未采用低价优先法计算价格分的，评标时应当在采用原报价进行评分的基础上增加其价格得分的1%—2%作为其价格分。组成联合体或者接受分包的小微企业与联合体内其他企业、分包企业之间存在直接控股、管理关系的，不享受价格扣除优惠政策。价格扣除比例或者价格分加分比例对小型企业和微型企业同等对待，不作区分。具体采购项目的价格扣除比例或者价格分加分比例，由采购人根据采购标的相关行业平均利润率、市场竞争状况等，在本办法规定的幅度内确定。"⟩
    methods := [.literal, .systematic]
    conclusion := "非预留价格扣除两档、联合档须有大中型企业一方（联合体有大中型成员；分包须由大中型企业作为投标人向小微企业分包，小微企业向上分包或全小微成员联合体不得联合档）、联合体分包30%份额门槛、控股管理排除、小型微型同等(第三款)、采购人在幅度内定比例、扣后价只用于评审；2021-01-01施行日前公告的不适用"
    scopeNote := "仅剩判断：成员是否属“大中型企业”（境外设立或落入第2条但书的企业模型一并按非小微处理，未单列）、分包报价中谁是投标人（模型约定 parts 第一项为投标人）；具体比例依行业平均利润率、市场竞争状况在幅度内确定（裁量）；工程价格分加分后可超过价格分满分，原文未设上限(points_can_exceed_full)" }
  (
    @RuleGauge.Policy.Offer.total,
    @RuleGauge.Policy.Offer.smallShare,
    @RuleGauge.Policy.Offer.bigSide,
    @RuleGauge.Policy.Offer.partnerOK)

end RuleGauge.Sources.Policy.Identity
