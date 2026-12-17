-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Collusion.Facts
import CnLaw.Semantics.Economic.GovernmentProcurement.Route.Choice

/-! 两种认定的法律后果。

| 认定 | 依据 | 后果 |
|---|---|---|
| 视为串通（第37条事实） | MOF87-037 | 投标无效；只在招标中适用 |
| 恶意串通（第74条情形） | MOF87-036 | 评标中发现的，评标委员会认定投标无效并书面报告财政部门；评标以外发现的，第36条没写由谁认定，交外部认定 |
| 恶意串通（第74条情形） | GPL-077 第一款 | 罚款 5‰–10‰、列入不良行为记录名单、1–3 年禁入等 |
| 恶意串通（第74条情形） | GPL-077 第二款 | 中标、成交无效 |
| 采购人一方参与 | GPR-074 → GPL-072 | 采购人、代理机构及其工作人员的责任 |

视为串通本身不触发 GPL-077 的处罚：第37条只规定"其投标无效"，而 GPL-077 第（三）项
要的是"恶意串通"，由 GPR-074 界定。主管机关若另行查明第74条情形，再走处罚路线。 -/
namespace RuleGauge.Collusion

/-- 一个采购项目中与串通有关的已查明事实。 -/
@[legal_model] structure Case where
  /-- 采购方式。财政部令第87号（含第36、37条）只适用于公开招标和邀请招标。 -/
  method : Route.Method
  /-- 第36条情形（及 GPR-040 的串通）是否在评审过程中发现（招标即"在评标过程中"）。
      为否时（如资格审查、定标后财政部门查处才查明），MOF87-036 不让评标委员会认定投标无效，
      GPR-040 的报告义务也不触发；投标效力交外部认定（`Effect.referred`）。
      第37条"视为串通"没写发现时点，不受此限。 -/
  inReview : Bool
  /-- 递交了投标文件或响应文件的供应商编号；联合体计一个。 -/
  bidders : List Nat
  /-- 已查明的第74条行为。 -/
  acts : List Act := []
  /-- 已查明的第37条事实。 -/
  links : List Link := []
  /-- MOF87-036：外部认定"妨碍其他投标人的竞争行为"的投标人。 -/
  obstructs : List Nat := []
  /-- MOF87-036：外部认定"损害采购人或者其他投标人的合法权益"的投标人。 -/
  harms : List Nat := []
  /-- 提供相同品牌产品的投标人对。串通认定（`effect`）刻意不读；MOF87-031 对计数和
      投标效力的影响见 `Shortage.countAfter`、`Shortage.bidVoid`。 -/
  sameBrand : List (Nat × Nat) := []
  /-- 任何统计意义上的相似度。本模块刻意不读，以免替代法定事实认定。 -/
  similarity : Nat → Nat → Nat := fun _ _ => 0

/-- 是否适用财政部令第87号（公开招标或邀请招标）。 -/
@[legal_model] def Case.tender (c : Case) : Bool := !c.method.nonTender

/-- 第37条只看"不同投标人"：把每条事实中的非投标人去掉。 -/
@[legal_model] def Case.bidLinks (c : Case) : List Link :=
  c.links.map fun l => { l with bidders := l.bidders.filter c.bidders.contains }

/-- 经 GPR-074 认定为恶意串通的供应商。 -/
@[legal_model] def malicious (c : Case) (s : Nat) : Bool :=
  c.acts.any fun a => a.holds && a.suppliers.contains s

/-- MOF87-037 视为串通投标的投标人（仅招标）。 -/
@[legal_model] def deemed (c : Case) (s : Nat) : Bool := c.tender && deemedTainted c.bidLinks s

@[legal_model] structure Effect where
  /-- MOF87-036 评标中发现、评标委员会认定投标无效，或 MOF87-037 视为串通投标而投标无效。 -/
  bidInvalid : Bool
  /-- 评审中发现时书面报告本级财政部门：招标中依 MOF87-036；GPR-040 第二句。GPR-040 只列了
      评标委员会、竞争性谈判小组、询价小组；磋商小组和单一来源的协商人员本模型照同一规则处理，
      条文未直接列明。 -/
  report : Bool
  /-- 第36条情形成立、该供应商在招标中投了标、但不是评标中发现，且没有因第37条无效：
      第36条不直接适用，投标效力交外部认定。 -/
  referred : Bool
  /-- GPL-077 第二款：经认定恶意串通的中标、成交无效。 -/
  awardVoid : Bool
  /-- GPL-077 第一款的处罚（罚款、列入名单、禁入等）。 -/
  penalty : Bool
  /-- 中标人仅因第37条投标无效：三部核心规范没有直接规定此时中标结果的效力。 -/
  awardOpen : Bool
  deriving DecidableEq, Repr

/-- 某供应商的后果。`winner` 是已确定的中标、成交供应商。 -/
@[legal_model] def effect (c : Case) (winner : Option Nat) (s : Nat) : Effect :=
  let m := malicious c s
  let bid := c.tender && c.bidders.contains s
  let g36 := Tender.reportInvalid m (c.obstructs.contains s) (c.harms.contains s)
  let invalid := bid && c.inReview && g36 || deemed c s
  { bidInvalid := invalid
    report := c.inReview && (m || invalid)
    referred := bid && !c.inReview && g36 && !deemed c s
    awardVoid := m && winner == some s
    penalty := m
    awardOpen := invalid && !m && winner == some s }

/-- 律师清单第16条：中标人投标仅因第37条（视为串通）无效、无人投诉时，中标结果怎么办。 -/
@[legal_auxiliary "并列解释或比较口径的选择参数，采纳与否由审查者决定。"]
inductive AwardReading where
  /-- GPR-071 第2款：其他违法行为"经改正后仍然影响或者可能影响中标、成交结果"的，依第1款
      处理（未签约的中标结果无效、另定或重新采购；已签未履行的撤销合同；已履行的赔偿）。 -/
  | viaGPR71
  /-- 交人工核（原 `awardOpen`）。 -/
  | pending
  deriving DecidableEq, Repr

-- 建议口径（律师清单第16条，待律师确认；第三轮复核后改）：交人工核——条例第71条第2款只管"违反政府采购法和本条例"的行为，"视为串通"出自87号令第37条，不当然落入；另一读法：`reading := .viaGPR71`（按第71条第2款转第1款处理为无效）
/-- 供应商 `s` 已被确定中标时，串通认定是否使中标结果无效。`some false` 只表示串通认定
    本身不使其无效，不排除其他事由。 -/
@[legal_model] def winnerAwardVoid (c : Case) (s : Nat) (reading : AwardReading := .pending) : Option Bool :=
  let e := effect c (some s) s
  if e.awardVoid then some true
  else if e.awardOpen then
    match reading with
    | .viaGPR71 => some true
    | .pending => none
  else some false

theorem deemed_iff (c : Case) (s : Nat) :
    deemed c s = true ↔ c.tender = true ∧ s ∈ c.bidders ∧
      ∃ l ∈ c.links, l.established = true ∧ s ∈ l.bidders ∧
        ∃ x ∈ l.bidders, x ∈ c.bidders ∧ x ≠ s := by
  simp only [deemed, deemedTainted, Case.bidLinks, Bool.and_eq_true, List.any_map,
    List.any_eq_true, Function.comp_def, taints_iff, List.mem_filter, List.contains_iff_mem]
  constructor
  · rintro ⟨t, l, hl, he, ⟨hs, hb⟩, x, ⟨hx, xb⟩, ne⟩
    exact ⟨t, hb, l, hl, he, hs, x, hx, xb, ne⟩
  · rintro ⟨t, hb, l, hl, he, hs, x, hx, xb, ne⟩
    exact ⟨t, l, hl, he, ⟨hs, hb⟩, x, ⟨hx, xb⟩, ne⟩

theorem deemed_bidder (c : Case) (s : Nat) (h : deemed c s = true) :
    c.tender = true ∧ s ∈ c.bidders :=
  let ⟨t, b, _⟩ := (deemed_iff c s).mp h
  ⟨t, b⟩

/-- 视为串通不需要认定任何意思联络：只要客观事实成立，涉及的每个投标人都投标无效。 -/
theorem deemed_both (c : Case) (l : Link) (hl : l ∈ c.links) (he : l.established = true)
    (a b : Nat) (ha : a ∈ l.bidders) (hb : b ∈ l.bidders) (ne : a ≠ b)
    (ta : a ∈ c.bidders) (tb : b ∈ c.bidders) (t : c.tender = true) (w : Option Nat) :
    (effect c w a).bidInvalid = true ∧ (effect c w b).bidInvalid = true := by
  have da : deemed c a = true := (deemed_iff c a).mpr ⟨t, ta, l, hl, he, ha, b, hb, tb, Ne.symm ne⟩
  have db : deemed c b = true := (deemed_iff c b).mpr ⟨t, tb, l, hl, he, hb, a, ha, ta, ne⟩
  simp [effect, da, db]

/-- 视为串通只波及同处某条已认定事实中的投标人，不波及其他投标人。 -/
theorem deemed_local (c : Case) (s : Nat)
    (h : ∀ l ∈ c.links, l.established = true → s ∈ l.bidders →
      ∀ x ∈ l.bidders, x ∈ c.bidders → x = s) : deemed c s = false := by
  cases d : deemed c s with
  | false => rfl
  | true =>
    obtain ⟨-, -, l, hl, he, hs, x, hx, xb, ne⟩ := (deemed_iff c s).mp d
    exact absurd (h l hl he hs x hx xb) ne

/-- 没有任何认定落在该供应商身上时，它不受任何不利后果。 -/
theorem innocent_untouched (c : Case) (w : Option Nat) (s : Nat)
    (m : malicious c s = false) (d : deemed c s = false)
    (o : s ∉ c.obstructs) (h : s ∉ c.harms) :
    effect c w s = ⟨false, false, false, false, false, false⟩ := by
  simp [effect, m, d, Tender.reportInvalid, o, h]

/-- 处罚和中标、成交无效等于恶意串通的认定结果（与发现时点无关）。 -/
theorem penalty_iff_malicious (c : Case) (w : Option Nat) (s : Nat) :
    (effect c w s).penalty = malicious c s ∧
    ((effect c w s).awardVoid = true ↔ malicious c s = true ∧ w = some s) := by
  simp [effect]

/-- 按构造：本模型的处罚和中标无效不读第37条事实。 -/
theorem penalty_ignores_links (c : Case) (ls : List Link) (w : Option Nat) (s : Nat) :
    (effect { c with links := ls } w s).penalty = (effect c w s).penalty ∧
    (effect { c with links := ls } w s).awardVoid = (effect c w s).awardVoid := by
  simp [effect, malicious]

/-- 按构造：本模型的串通认定 `effect` 不读同品牌名单和相似度。同品牌另按 MOF87-031
    影响计数和投标效力，见 `Shortage.countAfter`、`Shortage.bidVoid`。 -/
theorem brand_and_similarity_irrelevant (c : Case) (pairs : List (Nat × Nat))
    (f : Nat → Nat → Nat) (w : Option Nat) (s : Nat) :
    effect { c with sameBrand := pairs, similarity := f } w s = effect c w s := rfl

/-- 只有同品牌、没有第74条行为和第37条事实时，没有任何人构成任何一种串通，串通认定的
    各项后果都不发生。这不等于投标都有效、不影响有效家数：MOF87-031 在最低评标价法下使同品牌
    中未被选定者"其他投标无效"，综合评分法下投标仍有效但按一家计（`Shortage.same_brand_void`、
    `Shortage.brand_counts_as_one`）。 -/
theorem same_brand_alone (m : Route.Method) (r : Bool) (bs : List Nat) (pairs : List (Nat × Nat))
    (f : Nat → Nat → Nat) (w : Option Nat) (s : Nat) :
    effect { method := m, inReview := r, bidders := bs, sameBrand := pairs, similarity := f } w s =
      ⟨false, false, false, false, false, false⟩ := by
  apply innocent_untouched
  · simp [malicious]
  · simp [deemed, deemedTainted, Case.bidLinks]
  · simp
  · simp

/-- MOF87-036 只管"在评标过程中发现"的情形：不是评审中发现时，第36条情形不使投标无效，
    投标无效只剩第37条一途；第36条情形转外部认定，评审报告不触发。处罚不受发现时点影响。 -/
theorem late_found (c : Case) (h : c.inReview = false) (w : Option Nat) (s : Nat) :
    (effect c w s).bidInvalid = deemed c s ∧ (effect c w s).report = false ∧
    (effect c w s).referred = (c.tender && c.bidders.contains s &&
      Tender.reportInvalid (malicious c s) (c.obstructs.contains s) (c.harms.contains s) &&
      !deemed c s) ∧
    (effect c w s).penalty = malicious c s := by
  simp [effect, h]

/-- 反向检验：中标后财政部门才查明 1、2 协商报价（第74条第（三）项）。1 已中标：处罚、
    中标无效照常；但第36条不让评标委员会事后认定投标无效（修正前判为投标无效），转外部认定。
    同一事实在评标中发现时，投标无效并报告。 -/
theorem found_after_award :
    let c : Case := { method := .publicTender, inReview := false, bidders := [1, 2, 3],
                      acts := [.concertedContent [1, 2] true] }
    effect c (some 1) 1 = ⟨false, false, true, true, true, false⟩ ∧
    effect { c with inReview := true } (some 1) 1 = ⟨true, true, false, true, true, false⟩ := by
  decide +kernel

/-- 增加已认定的事实只会增加投标无效（单调）。 -/
theorem invalid_mono_links (c : Case) (l : Link) (w : Option Nat) (s : Nat)
    (h : (effect c w s).bidInvalid = true) :
    (effect { c with links := l :: c.links } w s).bidInvalid = true := by
  have hd : deemed c s = true → deemed { c with links := l :: c.links } s = true := by
    intro d
    obtain ⟨t, b, l', hl, rest⟩ := (deemed_iff c s).mp d
    exact (deemed_iff _ s).mpr ⟨t, b, l', List.mem_cons_of_mem _ hl, rest⟩
  simp only [effect, Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · exact .inl (by simpa [malicious, Case.tender] using h)
  · exact .inr (hd h)

theorem invalid_mono_acts (c : Case) (a : Act) (w : Option Nat) (s : Nat)
    (h : (effect c w s).bidInvalid = true) :
    (effect { c with acts := a :: c.acts } w s).bidInvalid = true := by
  have hm : malicious c s = true → malicious { c with acts := a :: c.acts } s = true := by
    intro m
    simp only [malicious, List.any_cons, Bool.or_eq_true] at m ⊢
    exact .inr m
  have hd : deemed { c with acts := a :: c.acts } s = deemed c s := rfl
  simp only [effect, Bool.or_eq_true, Bool.and_eq_true, Tender.reportInvalid, hd] at h ⊢
  rcases h with ⟨⟨b, ir⟩, (⟨m | o⟩ | r)⟩ | d
  · exact .inl ⟨⟨b, ir⟩, .inl (.inl (hm m))⟩
  · exact .inl ⟨⟨b, ir⟩, .inl (.inr o)⟩
  · exact .inl ⟨⟨b, ir⟩, .inr r⟩
  · exact .inr d

/-! ### 与 Contest/Liability 的衔接 -/

/-- 依 GPR-074 认定的行为，按 GPL-077 第一款第（三）项进入 `Contest.supplier`。 -/
@[legal_model] def supplierActs (c : Case) (s : Nat) : List Contest.SupplierAct :=
  (c.acts.filter fun a => a.suppliers.contains s).map fun a => .concerted a.toCoordination

theorem acts_any_band (c : Case) (s : Nat) :
    (supplierActs c s).any Contest.attractsBand = malicious c s ∧
    (supplierActs c s).any Contest.directInvalid = malicious c s := by
  have key : ∀ a : Act, (a.suppliers.contains s && Contest.collusion a.toCoordination) =
      (a.holds && a.suppliers.contains s) := by
    intro a; rw [← holds_eq_collusion, Bool.and_comm]
  simp only [supplierActs, List.any_map, List.any_filter, malicious, Function.comp_def,
    Contest.attractsBand, Contest.directInvalid, key]
  simp

/-- 恶意串通的处罚即 GPL-077：罚款千分之五至千分之十、列入名单、一至三年禁入、
    中标成交无效；没有第74条情形则一项都不发生。 -/
theorem penalty_is_gpl077 (c : Case) (s gain : Nat) (serious crime : Bool) :
    let e := Contest.supplier (supplierActs c s) {} gain serious crime
    e.fine = (if malicious c s then .fiveToTen else .noFineHere) ∧
    e.listed = malicious c s ∧
    e.exclusion = (if malicious c s then some Contest.exclusionYears else none) ∧
    e.invalid = malicious c s ∧
    e.confiscate = (malicious c s && decide (gain > 0)) ∧
    e.licenceReview = (malicious c s && serious) ∧
    e.criminalReferral = (malicious c s && crime) := by
  obtain ⟨h1, h2⟩ := acts_any_band c s
  simp [Contest.supplier, Contest.failedNotice, h1, h2]

/-- 采购人一方参与的第74条行为，按 GPL-072 处理。 -/
@[legal_model] def buyerSideBreaches (c : Case) : List Contest.Breach :=
  (c.acts.filter fun a => a.buyerSide && a.holds).map fun a => .colluded a.toCoordination

/-- 这些行为对采购人、采购代理机构及其工作人员一律落入 Contest 的"廉洁"责任档
    （GPL-072 第（一）项）。 -/
theorem buyer_side_integrity (c : Case) (who : Contest.Participant) :
    ∀ x ∈ buyerSideBreaches c, Contest.track who x = .integrity := by
  intro x hx
  simp only [buyerSideBreaches, List.mem_map, List.mem_filter, Bool.and_eq_true] at hx
  obtain ⟨a, ⟨-, -, h⟩, rfl⟩ := hx
  simp [Contest.track, ← holds_eq_collusion, h]

/-- 按构造：本模型的采购人一方责任清单不读第37条事实。 -/
theorem links_never_reach_buyer (c : Case) (ls : List Link) :
    buyerSideBreaches { c with links := ls } = buyerSideBreaches c := rfl

end RuleGauge.Collusion

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Collusion.Effect

@[legal_model] def ruleMOF87036 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 36, "条文"⟩,
      "投标人应当遵循公平竞争的原则，不得恶意串通，不得妨碍其他投标人的竞争行为，不得损害采购人或者其他投标人的合法权益。在评标过程中发现投标人有上述情形的，评标委员会应当认定其投标无效，并书面报告本级财政部门。"⟩
    methods := [.literal, .systematic]
    conclusion := "恶意串通（按GPR-074认定）、妨碍竞争、损害合法权益三类事由：招标中投了标且在评标过程中发现的，评标委员会认定投标无效并书面报告财政部门；评标以外发现的不适用本条，转外部认定，处罚不受影响"
    scopeNote := "仅剩判断：是否恶意串通、是否\"妨碍\"其他投标人竞争、是否\"损害\"合法权益；评标以外发现时投标效力由谁认定本条未写，模型转外部认定；发现时点已按供应商分别判断"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 37, "条文"⟩,
      "有下列情形之一的，视为投标人串通投标，其投标无效：（一）不同投标人的投标文件由同一单位或者个人编制；（二）不同投标人委托同一单位或者个人办理投标事宜；（三）不同投标人的投标文件载明的项目管理成员或者联系人员为同一人；（四）不同投标人的投标文件异常一致或者投标报价呈规律性差异；（五）不同投标人的投标文件相互混装；（六）不同投标人的投标保证金从同一单位或者个人的账户转出。"⟩, .relatedProvision, "六项（第四项两支）客观事实对不同投标人视为串通、投标无效且不需证明意思联络、只及于同处事实的投标人、仅适用招标、与不足三家衔接"⟩] }
  (
    @RuleGauge.Collusion.Case.tender,
    @RuleGauge.Collusion.effect)

@[legal_model] def ruleMOF87037 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 37, "条文"⟩,
      "有下列情形之一的，视为投标人串通投标，其投标无效：（一）不同投标人的投标文件由同一单位或者个人编制；（二）不同投标人委托同一单位或者个人办理投标事宜；（三）不同投标人的投标文件载明的项目管理成员或者联系人员为同一人；（四）不同投标人的投标文件异常一致或者投标报价呈规律性差异；（五）不同投标人的投标文件相互混装；（六）不同投标人的投标保证金从同一单位或者个人的账户转出。"⟩
    methods := [.literal, .systematic]
    conclusion := "六项（第四项两支）客观事实对不同投标人视为串通、投标无效且不需证明意思联络、只及于同处事实的投标人、仅适用招标、与不足三家衔接"
    scopeNote := "六项事实及“异常”“规律性”为外部认定，不得用相似度替代；仅因本条投标无效的中标人其中标结果效力三部规范未直接规定" }
  (
    @RuleGauge.Collusion.Case.bidLinks,
    @RuleGauge.Collusion.deemed)

@[legal_model] def ruleGPR074 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 74, "条文"⟩,
      "有下列情形之一的，属于恶意串通，对供应商依照政府采购法第七十七条第一款的规定追究法律责任，对采购人、采购代理机构及其工作人员依照政府采购法第七十二条的规定追究法律责任：（一）供应商直接或者间接从采购人或者采购代理机构处获得其他供应商的相关情况并修改其投标文件或者响应文件；（二）供应商按照采购人或者采购代理机构的授意撤换、修改投标文件或者响应文件；（三）供应商之间协商报价、技术方案等投标文件或者响应文件的实质性内容；（四）属于同一集团、协会、商会等组织成员的供应商按照该组织要求协同参加政府采购活动；（五）供应商之间事先约定由某一特定供应商中标、成交；（六）供应商之间商定部分供应商放弃参加政府采购活动或者放弃中标、成交；（七）供应商与采购人或者采购代理机构之间、供应商相互之间，为谋求特定供应商中标、成交或者排斥其他供应商的其他串通行为。"⟩
    methods := [.literal, .systematic]
    conclusion := "七项恶意串通的要件、供应商依GPL-077与采购人一方依GPL-072分流、与第37条视为串通的范围对照"
    scopeNote := "各项要件（获得并修改、授意、协商、按组织要求、事先约定、商定、谋求目的）的证据认定为外部输入；第（一）项“间接”获得时采购人一方是否须知情未另设要件"
    supporting := [
      ⟨⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 36, "条文"⟩,
      "投标人应当遵循公平竞争的原则，不得恶意串通，不得妨碍其他投标人的竞争行为，不得损害采购人或者其他投标人的合法权益。在评标过程中发现投标人有上述情形的，评标委员会应当认定其投标无效，并书面报告本级财政部门。"⟩, .companionNorm, "恶意串通（按GPR-074认定）、妨碍竞争、损害合法权益三类事由：招标中投了标且在评标过程中发现的，评标委员会认定投标无效并书面报告财政部门；评标以外发现的不适用本条，转外部认定，处罚不受影响"⟩] }
  (
    @RuleGauge.Collusion.malicious,
    @RuleGauge.Collusion.buyerSideBreaches)

@[legal_model] def ruleGPL077 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.registered "cn_05_032", "2014-08-31", 77, "条文"⟩,
      "供应商有下列情形之一的，处以采购金额千分之五以上千分之十以下的罚款，列入不良行为记录名单，在一至三年内禁止参加政府采购活动，有违法所得的，并处没收违法所得，情节严重的，由工商行政管理机关吊销营业执照；构成犯罪的，依法追究刑事责任：（一）提供虚假材料谋取中标、成交的；（二）采取不正当手段诋毁、排挤其他供应商的；（三）与采购人、其他供应商或者采购代理机构恶意串通的；（四）向采购人、采购代理机构行贿或者提供其他不正当利益的；（五）在招标采购过程中与采购人进行协商谈判的；（六）拒绝有关部门监督检查或者提供虚假情况的。供应商有前款第（一）至（五）项情形之一的，中标、成交无效。"⟩
    methods := [.literal, .systematic]
    conclusion := "六项罚款列名禁入、前五项中标成交无效、第（三）项恶意串通按GPR-074认定后接入"
    scopeNote := "罚款在5‰至10‰内的具体数额、情节严重、违法所得、构成犯罪为外部输入；视为串通（MOF87-037）不经另行认定不进入本条"
    supporting := [
      ⟨⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 74, "条文"⟩,
      "有下列情形之一的，属于恶意串通，对供应商依照政府采购法第七十七条第一款的规定追究法律责任，对采购人、采购代理机构及其工作人员依照政府采购法第七十二条的规定追究法律责任：（一）供应商直接或者间接从采购人或者采购代理机构处获得其他供应商的相关情况并修改其投标文件或者响应文件；（二）供应商按照采购人或者采购代理机构的授意撤换、修改投标文件或者响应文件；（三）供应商之间协商报价、技术方案等投标文件或者响应文件的实质性内容；（四）属于同一集团、协会、商会等组织成员的供应商按照该组织要求协同参加政府采购活动；（五）供应商之间事先约定由某一特定供应商中标、成交；（六）供应商之间商定部分供应商放弃参加政府采购活动或者放弃中标、成交；（七）供应商与采购人或者采购代理机构之间、供应商相互之间，为谋求特定供应商中标、成交或者排斥其他供应商的其他串通行为。"⟩, .companionNorm, "七项恶意串通的要件、供应商依GPL-077与采购人一方依GPL-072分流、与第37条视为串通的范围对照"⟩] }
  (
    @RuleGauge.Collusion.winnerAwardVoid,
    @RuleGauge.Collusion.supplierActs)

end RuleGauge.Sources.Collusion.Effect
