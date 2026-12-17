-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Tender.Submission
import CnLaw.Semantics.Economic.GovernmentProcurement.Contest.Liability

/-! 串通认定的事实层。两张法定清单分开建模。

* 《政府采购法实施条例》第七十四条（GPR-074）七项"属于恶意串通"：每项由若干要件组成，
  "获得并修改""授意""协商""按组织要求""事先约定""商定""为谋求"等要件都是主管机关或
  评审组织另行认定的布尔事实。
* 财政部令第87号第三十七条（MOF87-037）六项"视为投标人串通投标"：只看客观事实是否成立，
  条文不要求证明意思联络。第（四）项的"异常一致""规律性差异"同样作为外部认定的布尔输入。

报价相似度、同品牌、地址相近、设备指纹等都不是本层的输入。 -/
namespace RuleGauge.Collusion

/-- 名单中至少有两个不同编号。对应第74条第（三）至（七）项的"供应商之间"和第37条的"不同投标人"。 -/
@[legal_model] def twoParties (xs : List Nat) : Bool := xs.any fun a => xs.any fun b => a != b

theorem twoParties_iff (xs : List Nat) :
    twoParties xs = true ↔ ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b := by
  simp [twoParties, List.any_eq_true]

theorem single_not_two (a : Nat) (n : Nat) : twoParties (List.replicate n a) = false := by
  cases h : twoParties (List.replicate n a) with
  | false => rfl
  | true =>
    obtain ⟨x, hx, y, hy, ne⟩ := (twoParties_iff _).mp h
    simp [List.mem_replicate] at hx hy
    exact absurd (hx.2.trans hy.2.symm) ne

/-- 第74条的项号。 -/
@[legal_model, legal_non_action] inductive Item74 where
  | tipOff | instructed | concertedContent | orgDirected | designatedWinner | abandonment | other
  deriving DecidableEq, Repr

/-- 一个已查明的行为（GPR-074）。编号是供应商编号，不要求是投标人：第（六）项放弃参加的
    供应商可以根本没有投标。每个 Bool 都是另行认定的事实要件。 -/
@[legal_auxiliary "案情输入或内部分类，用于区分计算分支。分类本身不产生法律效果。"]
inductive Act where
  /-- 第（一）项：供应商直接或者间接从采购人或者采购代理机构处获得其他供应商的相关情况
      (`obtained`)，并修改其投标文件或者响应文件 (`revised`)。 -/
  | tipOff (supplier : Nat) (obtained revised : Bool)
  /-- 第（二）项：供应商按照采购人或者采购代理机构的授意 (`instruction`)
      撤换、修改投标文件或者响应文件 (`changed`)。 -/
  | instructed (supplier : Nat) (instruction changed : Bool)
  /-- 第（三）项：供应商之间协商报价、技术方案等投标文件或者响应文件的实质性内容。 -/
  | concertedContent (suppliers : List Nat) (negotiatedSubstance : Bool)
  /-- 第（四）项：属于同一集团、协会、商会等组织成员 (`members`) 的供应商，按照该组织要求
      (`orgRequired`) 协同参加政府采购活动 (`coordinated`)。 -/
  | orgDirected (suppliers : List Nat) (members orgRequired coordinated : Bool)
  /-- 第（五）项：供应商之间事先约定由某一特定供应商中标、成交。 -/
  | designatedWinner (suppliers : List Nat) (agreedInAdvance : Bool)
  /-- 第（六）项：供应商之间商定部分供应商放弃参加政府采购活动或者放弃中标、成交。 -/
  | abandonment (suppliers : List Nat) (agreed : Bool)
  /-- 第（七）项：供应商与采购人或者采购代理机构之间 (`withBuyerSide`)、供应商相互之间，
      为谋求特定供应商中标、成交或者排斥其他供应商 (`aim`) 的其他串通行为 (`colluded`)。 -/
  | other (suppliers : List Nat) (withBuyerSide colluded aim : Bool)
  deriving Repr

@[legal_model] def Act.item : Act → Item74
  | .tipOff .. => .tipOff
  | .instructed .. => .instructed
  | .concertedContent .. => .concertedContent
  | .orgDirected .. => .orgDirected
  | .designatedWinner .. => .designatedWinner
  | .abandonment .. => .abandonment
  | .other .. => .other

/-- GPR-074 各项要件是否全部成立。 -/
@[legal_model] def Act.holds : Act → Bool
  | .tipOff _ got revised => got && revised
  | .instructed _ order changed => order && changed
  | .concertedContent xs agreed => twoParties xs && agreed
  | .orgDirected xs members required joint => members && required && (twoParties xs && joint)
  | .designatedWinner xs agreed => twoParties xs && agreed
  | .abandonment xs agreed => twoParties xs && agreed
  | .other xs buyer colluded aim => ((buyer && !xs.isEmpty || twoParties xs) && colluded) && aim

/-- 被认定参与的供应商（依 GPL-077 第一款追责的对象）。 -/
@[legal_model] def Act.suppliers : Act → List Nat
  | .tipOff s _ _ | .instructed s _ _ => [s]
  | .concertedContent xs _ | .orgDirected xs _ _ _ | .designatedWinner xs _
  | .abandonment xs _ | .other xs _ _ _ => xs

/-- 采购人、采购代理机构一方是否是该项的当事方（依 GPL-072 追责）。第（一）（二）项的信息
    或授意来自采购人一方；第（七）项看具体行为。 -/
@[legal_model] def Act.buyerSide : Act → Bool
  | .tipOff .. | .instructed .. => true
  | .other _ b _ _ => b
  | _ => false

/-- 落到 `Contest.Coordination`（Contest/Liability 已有的七类串通）上。 -/
@[legal_model] def Act.toCoordination : Act → Contest.Coordination
  | .tipOff _ got revised => .access got revised
  | .instructed _ order changed => .instructed (order && changed)
  | .concertedContent xs agreed =>
    if twoParties xs && agreed then .agreedMaterialTerms else .other false false
  | .orgDirected xs members required joint =>
    .organization (members && required) (twoParties xs && joint)
  | .designatedWinner xs agreed =>
    if twoParties xs && agreed then .designatedWinner else .other false false
  | .abandonment xs agreed =>
    if twoParties xs && agreed then .agreedAbandonment else .other false false
  | .other xs buyer colluded aim => .other ((buyer && !xs.isEmpty || twoParties xs) && colluded) aim

/-- 本模块的要件判断与 Contest/Liability 的 `collusion` 完全一致。 -/
theorem holds_eq_collusion (a : Act) : a.holds = Contest.collusion a.toCoordination := by
  cases a with
  | concertedContent xs g | designatedWinner xs g | abandonment xs g =>
    simp only [Act.holds, Act.toCoordination]
    generalize twoParties xs = t
    cases t <;> cases g <;> rfl
  | _ => simp [Act.holds, Act.toCoordination, Contest.collusion, Bool.and_assoc]

/-- 第（三）（五）（六）项都要求认定意思联络本身；只有一方或没有约定都不成立。 -/
theorem agreement_required (xs : List Nat) :
    (Act.concertedContent xs false).holds = false ∧
    (Act.designatedWinner xs false).holds = false ∧
    (Act.abandonment xs false).holds = false ∧
    ∀ (a : Nat) (n : Nat) (g : Bool),
      (Act.concertedContent (List.replicate n a) g).holds = false := by
  refine ⟨by simp [Act.holds], by simp [Act.holds], by simp [Act.holds], ?_⟩
  intro a n g
  simp [Act.holds, single_not_two]

/-- 第（四）项：同属一个集团或协会本身不够，还要有该组织的要求和协同参加。 -/
theorem membership_alone (xs : List Nat) (joint : Bool) :
    (Act.orgDirected xs true false joint).holds = false ∧
    (Act.orgDirected xs true true false).holds = false := by
  simp [Act.holds]

/-- 第（一）项：获得信息而未修改文件不成立；第（二）项：有授意而未撤换修改不成立。 -/
theorem act_needs_change (s : Nat) :
    (Act.tipOff s true false).holds = false ∧ (Act.instructed s true false).holds = false := by
  simp [Act.holds]

/-- 第（七）项兜底：必须同时有串通行为和"谋求特定供应商中标、成交或者排斥其他供应商"的目的。 -/
theorem other_needs_aim (xs : List Nat) (b c : Bool) :
    (Act.other xs b c false).holds = false ∧ (Act.other xs b false true).holds = false := by
  simp [Act.holds]

/-! ### 第37条 -/

/-- 第37条六项。第（四）项分两支：异常一致、报价呈规律性差异。 -/
@[legal_model, legal_non_action] inductive Ground37 where
  | sameAuthor | sameAgent | sameManagerOrContact | abnormallyAlike | patternedQuotes
  | mixedFiles | sameBondAccount
  deriving DecidableEq, Repr

/-- 第37条项号。 -/
@[legal_model] def Ground37.item : Ground37 → Nat
  | .sameAuthor => 1
  | .sameAgent => 2
  | .sameManagerOrContact => 3
  | .abnormallyAlike | .patternedQuotes => 4
  | .mixedFiles => 5
  | .sameBondAccount => 6

/-- 一条已查明的第37条事实：哪些投标人的文件由同一单位或个人编制、委托同一单位或个人办理、
    载明同一项目管理成员或联系人、异常一致或报价呈规律性差异、相互混装、保证金从同一
    账户转出。联合体以一个投标人计（GPL-024），其成员不分别列号。`established` 是外部认定。 -/
@[legal_model] structure Link where
  ground : Ground37
  bidders : List Nat
  established : Bool
  deriving Repr

/-- 第37条：事实成立，且该投标人与至少一个**不同**投标人同处这条事实中。 -/
@[legal_model] def Link.taints (l : Link) (b : Nat) : Bool :=
  l.established && l.bidders.contains b && l.bidders.any (· != b)

@[legal_model] def deemedTainted (links : List Link) (b : Nat) : Bool := links.any (·.taints b)

theorem taints_iff (l : Link) (b : Nat) :
    l.taints b = true ↔ l.established = true ∧ b ∈ l.bidders ∧ ∃ c ∈ l.bidders, c ≠ b := by
  simp [Link.taints, List.any_eq_true, and_assoc]

/-- 只涉及一个投标人（如一个联合体内部共用联系人）的事实不构成第37条情形。 -/
theorem one_bidder_no_link (g : Ground37) (b n : Nat) (e : Bool) (x : Nat) :
    Link.taints ⟨g, List.replicate n b, e⟩ x = false := by
  cases h : Link.taints ⟨g, List.replicate n b, e⟩ x with
  | false => rfl
  | true =>
    obtain ⟨-, hx, c, hc, ne⟩ := (taints_iff _ _).mp h
    simp [List.mem_replicate] at hx hc
    exact absurd (hc.2.trans hx.2.symm) ne

/-- 把一条第37条事实展开成 Tender/Submission 的两两事实 `PairFacts`。 -/
@[legal_model] def Ground37.pair (g : Ground37) (x y : Nat) : Tender.PairFacts :=
  ⟨x, y, g == .sameAuthor, g == .sameAgent, g == .sameManagerOrContact, g == .abnormallyAlike,
   g == .patternedQuotes, g == .mixedFiles, g == .sameBondAccount⟩

@[legal_model] def Link.pairs (l : Link) : List Tender.PairFacts :=
  if l.established then
    l.bidders.flatMap fun x => (l.bidders.filter (· != x)).map (l.ground.pair x)
  else []

theorem pair_grounded (g : Ground37) (x y : Nat) :
    (Tender.grounds (g.pair x y)).any id = true := by
  cases g <;> simp [Ground37.pair, Tender.grounds]

/-- 与 Tender/Submission 的 `tainted` 一致：多方事实等价于其两两展开。 -/
theorem deemed_eq_tainted (links : List Link) (b : Nat) :
    deemedTainted links b = Tender.tainted b (links.flatMap Link.pairs) := by
  apply Bool.eq_iff_iff.mpr
  simp only [deemedTainted, Tender.tainted, List.any_eq_true, List.mem_flatMap]
  constructor
  · rintro ⟨l, hl, ht⟩
    obtain ⟨he, hb, c, hc, ne⟩ := (taints_iff _ _).mp ht
    refine ⟨l.ground.pair b c, ⟨l, hl, ?_⟩, ?_⟩
    · simp only [Link.pairs, he, ite_true, List.mem_flatMap, List.mem_map, List.mem_filter]
      exact ⟨b, hb, c, ⟨hc, by simpa using ne⟩, rfl⟩
    · have := pair_grounded l.ground b c
      simp [Tender.deemed, Ground37.pair, Ne.symm ne] at this ⊢
      simpa [Ground37.pair] using this
  · rintro ⟨p, ⟨l, hl, hp⟩, hit⟩
    refine ⟨l, hl, ?_⟩
    by_cases he : l.established = true
    · simp only [Link.pairs, he, ite_true, List.mem_flatMap, List.mem_map, List.mem_filter] at hp
      obtain ⟨x, hx, y, ⟨hy, ne⟩, rfl⟩ := hp
      have ne' : y ≠ x := by simpa using ne
      have side : b = x ∨ b = y := by
        simp [Ground37.pair] at hit
        exact hit.1
      apply (taints_iff _ _).mpr
      rcases side with rfl | rfl
      · exact ⟨he, hx, y, hy, ne'⟩
      · exact ⟨he, hy, x, hx, Ne.symm ne'⟩
    · simp [Link.pairs, he] at hp

end RuleGauge.Collusion

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Collusion.Facts

@[legal_model] def item74Terms : CnLaw.LegalModel (List RuleGauge.Collusion.Item74) :=
  ⟨{ source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 74, "条文"⟩,
      "第七十四条有下列情形之一的，属于恶意串通，对供应商依照政府采购法第七十七条第一款的规定追究法律责任，对采购人、采购代理机构及其工作人员依照政府采购法第七十二条的规定追究法律责任：（一）供应商直接或者间接从采购人或者采购代理机构处获得其他供应商的相关情况并修改其投标文件或者响应文件；（二）供应商按照采购人或者采购代理机构的授意撤换、修改投标文件或者响应文件；（三）供应商之间协商报价、技术方案等投标文件或者响应文件的实质性内容；（四）属于同一集团、协会、商会等组织成员的供应商按照该组织要求协同参加政府采购活动；（五）供应商之间事先约定由某一特定供应商中标、成交；（六）供应商之间商定部分供应商放弃参加政府采购活动或者放弃中标、成交；（七）供应商与采购人或者采购代理机构之间、供应商相互之间，为谋求特定供应商中标、成交或者排斥其他供应商的其他串通行为。"⟩
     methods := [.literal, .systematic]
     conclusion := "项号只标识事实类型。行为及意思联络要件由 Act.holds 分别核对。"
     scopeNote := "GPR-074，仅列举下表所对应的原文术语。" },
   [.tipOff, .instructed, .concertedContent, .orgDirected, .designatedWinner, .abandonment, .other]⟩

@[legal_model] def item74TermsMapping : CnLaw.LegalModel.EnumerationMapping item74Terms where
  entries := [
    ("获得其他供应商的相关情况", [.tipOff]),
    ("撤换、修改", [.instructed]),
    ("协商报价", [.concertedContent]),
    ("按照该组织要求", [.orgDirected]),
    ("事先约定", [.designatedWinner]),
    ("放弃参加", [.abandonment]),
    ("其他串通行为", [.other])]

@[legal_model] def ground37Terms : CnLaw.LegalModel (List RuleGauge.Collusion.Ground37) :=
  ⟨{ source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 37, "条文"⟩,
      "第三十七条有下列情形之一的，视为投标人串通投标，其投标无效：（一）不同投标人的投标文件由同一单位或者个人编制；（二）不同投标人委托同一单位或者个人办理投标事宜；（三）不同投标人的投标文件载明的项目管理成员或者联系人员为同一人；（四）不同投标人的投标文件异常一致或者投标报价呈规律性差异；（五）不同投标人的投标文件相互混装；（六）不同投标人的投标保证金从同一单位或者个人的账户转出。"⟩
     methods := [.literal, .systematic]
     conclusion := "第四项拆成两个并列事实。两者均映射回第四项，投标无效与行政处罚分开审查。"
     scopeNote := "MOF87-037，仅列举下表所对应的原文术语。" },
   [.sameAuthor, .sameAgent, .sameManagerOrContact, .abnormallyAlike, .patternedQuotes, .mixedFiles, .sameBondAccount]⟩

@[legal_model] def ground37TermsMapping : CnLaw.LegalModel.EnumerationMapping ground37Terms where
  entries := [
    ("同一单位或者个人编制", [.sameAuthor]),
    ("办理投标事宜", [.sameAgent]),
    ("项目管理成员或者联系人员", [.sameManagerOrContact]),
    ("异常一致", [.abnormallyAlike]),
    ("呈规律性差异", [.patternedQuotes]),
    ("相互混装", [.mixedFiles]),
    ("账户转出", [.sameBondAccount])]

@[legal_model] def ruleGPR074 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 74, "条文"⟩,
      "有下列情形之一的，属于恶意串通，对供应商依照政府采购法第七十七条第一款的规定追究法律责任，对采购人、采购代理机构及其工作人员依照政府采购法第七十二条的规定追究法律责任：（一）供应商直接或者间接从采购人或者采购代理机构处获得其他供应商的相关情况并修改其投标文件或者响应文件；（二）供应商按照采购人或者采购代理机构的授意撤换、修改投标文件或者响应文件；（三）供应商之间协商报价、技术方案等投标文件或者响应文件的实质性内容；（四）属于同一集团、协会、商会等组织成员的供应商按照该组织要求协同参加政府采购活动；（五）供应商之间事先约定由某一特定供应商中标、成交；（六）供应商之间商定部分供应商放弃参加政府采购活动或者放弃中标、成交；（七）供应商与采购人或者采购代理机构之间、供应商相互之间，为谋求特定供应商中标、成交或者排斥其他供应商的其他串通行为。"⟩
    methods := [.literal, .systematic]
    conclusion := "七项恶意串通的要件、供应商依GPL-077与采购人一方依GPL-072分流、与第37条视为串通的范围对照"
    scopeNote := "各项要件（获得并修改、授意、协商、按组织要求、事先约定、商定、谋求目的）的证据认定为外部输入；第（一）项“间接”获得时采购人一方是否须知情未另设要件" }
  (
    @RuleGauge.Collusion.twoParties,
    @RuleGauge.Collusion.Act.item,
    @RuleGauge.Collusion.Act.holds,
    @RuleGauge.Collusion.Act.suppliers,
    @RuleGauge.Collusion.Act.buyerSide,
    @RuleGauge.Collusion.Act.toCoordination)

@[legal_model] def ruleMOF87037 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 37, "条文"⟩,
      "有下列情形之一的，视为投标人串通投标，其投标无效：（一）不同投标人的投标文件由同一单位或者个人编制；（二）不同投标人委托同一单位或者个人办理投标事宜；（三）不同投标人的投标文件载明的项目管理成员或者联系人员为同一人；（四）不同投标人的投标文件异常一致或者投标报价呈规律性差异；（五）不同投标人的投标文件相互混装；（六）不同投标人的投标保证金从同一单位或者个人的账户转出。"⟩
    methods := [.literal, .systematic]
    conclusion := "六项（第四项两支）客观事实对不同投标人视为串通、投标无效且不需证明意思联络、只及于同处事实的投标人、仅适用招标、与不足三家衔接"
    scopeNote := "六项事实及“异常”“规律性”为外部认定，不得用相似度替代；仅因本条投标无效的中标人其中标结果效力三部规范未直接规定" }
  (
    @RuleGauge.Collusion.Ground37.item,
    @RuleGauge.Collusion.Link.taints,
    @RuleGauge.Collusion.deemedTainted,
    @RuleGauge.Collusion.Ground37.pair,
    @RuleGauge.Collusion.Link.pairs)

end RuleGauge.Sources.Collusion.Facts
