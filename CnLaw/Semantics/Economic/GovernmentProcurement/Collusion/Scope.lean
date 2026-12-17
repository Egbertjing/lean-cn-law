-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.Collusion.Effect

/-! GPR-074 与 MOF87-037 两张清单的覆盖范围对照。逐项对照表见
`docs/mapping/economic/government-procurement.md`。这里证明的是结构性差异：

1. 第37条的六项事实单独成立时：投标无效，但不处罚、不依 GPL-077 宣告中标无效；
2. 第74条的七项单独成立时（没有任何第37条事实）：处罚并中标、成交无效；投标无效只在
   评标中发现时发生（MOF87-036），否则转外部认定；
3. 非招标方式（谈判、磋商、询价、单一来源）中第37条完全不适用，第74条照常适用；
4. 没有投标的供应商（第74条第（六）项"放弃参加"）只能被处罚，没有投标可宣告无效；
5. 按本模型约定，采购人一方只经第74条进入 GPL-072；第37条事实不进入采购人一方的责任清单。 -/
namespace RuleGauge.Collusion

/-- 只有第37条事实的项目：两名不同投标人同处一条已认定事实。 -/
@[legal_model] def deemedOnly (m : Route.Method) (g : Ground37) (a b : Nat) : Case :=
  { method := m, inReview := true, bidders := [a, b], links := [⟨g, [a, b], true⟩] }

/-- 第37条每一项（含第（四）项两支）单独成立：两人投标无效并报告财政部门，
    但不罚款、不列名单、不禁入，GPL-077 第二款的中标无效也不发生；
    若其中一人已被确定中标，其效力在三部核心规范中没有直接规定（`awardOpen`）。 -/
theorem only37 (g : Ground37) (a b : Nat) (ne : a ≠ b) (m : Route.Method)
    (t : m.nonTender = false) :
    let c := deemedOnly m g a b
    (effect c (some a) a).bidInvalid = true ∧ (effect c (some a) b).bidInvalid = true ∧
    (effect c (some a) a).report = true ∧
    (effect c (some a) a).penalty = false ∧ (effect c (some a) a).awardVoid = false ∧
    (effect c (some a) a).awardOpen = true := by
  intro c
  have tc : c.tender = true := by simp [c, deemedOnly, Case.tender, t]
  obtain ⟨ha, hb⟩ := deemed_both c ⟨g, [a, b], true⟩ (by simp [c, deemedOnly]) rfl a b
    (by simp) (by simp) ne (by simp [c, deemedOnly]) (by simp [c, deemedOnly]) tc (some a)
  have nm : malicious c a = false := by simp [c, deemedOnly, malicious]
  have ir : c.inReview = true := rfl
  refine ⟨ha, hb, ?_, ?_, ?_, ?_⟩ <;> simp_all [effect]

/-- 第74条任一项单独成立（没有第37条事实）：处罚，中标、成交无效；在招标中、该供应商投了标
    且在评标中发现（`r`）的，投标也无效（MOF87-036）；不是评标中发现的，转外部认定。
    第37条在此不起作用。 -/
theorem only74 (x : Act) (h : x.holds = true) (s : Nat) (hs : s ∈ x.suppliers)
    (m : Route.Method) (r : Bool) (bs : List Nat) :
    let c : Case := { method := m, inReview := r, bidders := bs, acts := [x] }
    deemed c s = false ∧ (effect c (some s) s).penalty = true ∧
    (effect c (some s) s).awardVoid = true ∧
    (effect c (some s) s).bidInvalid = (r && !m.nonTender && bs.contains s) ∧
    (effect c (some s) s).referred = (!r && !m.nonTender && bs.contains s) ∧
    (effect c (some s) s).awardOpen = false := by
  intro c
  have hm : malicious c s = true := by simp [c, malicious, h, hs]
  have hd : deemed c s = false := by simp [c, deemed, deemedTainted, Case.bidLinks]
  cases r <;> simp [effect, hm, hd, Tender.reportInvalid, Case.tender, c]

/-- 非招标方式：第37条事实无论多少都不产生任何后果；只有第74条（经认定）起作用。 -/
theorem nonTender_only74 (c : Case) (t : c.method.nonTender = true) (w : Option Nat) (s : Nat) :
    effect c w s = ⟨false, c.inReview && malicious c s, false, malicious c s && w == some s,
      malicious c s, false⟩ := by
  have hd : deemed c s = false := by simp [deemed, Case.tender, t]
  simp [effect, hd, Case.tender, t]

/-- 没有投标的供应商（如按第（六）项约定放弃参加者）：无投标可宣告无效，
    只剩 GPL-077 的处罚。 -/
theorem abstainer (c : Case) (s : Nat) (hs : s ∉ c.bidders) (w : Option Nat) :
    (effect c w s).bidInvalid = false ∧ (effect c w s).awardOpen = false ∧
    (effect c w s).penalty = malicious c s := by
  have hd : deemed c s = false := by
    cases d : deemed c s with
    | false => rfl
    | true => exact absurd (deemed_bidder c s d).2 hs
  simp [effect, hd, hs]

/-- 算例：1、2 约定由 2 投标、1 放弃（第（六）项），2、3、4 投标。1 被处罚但无投标无效可言；
    2 投标无效且被处罚。 -/
theorem abandonment_example :
    let c : Case := { method := .publicTender, inReview := true, bidders := [2, 3, 4],
                      acts := [.abandonment [1, 2] true] }
    effect c none 1 = ⟨false, true, false, false, true, false⟩ ∧
    effect c none 2 = ⟨true, true, false, false, true, false⟩ ∧
    effect c none 3 = ⟨false, false, false, false, false, false⟩ := by
  decide +kernel

/-- 第（一）（二）项成立时，按本模型约定采购人、代理机构及其工作人员进入 GPL-072。
    第（一）项"间接"获得信息时采购人一方是否须知情，条文未单列要件，本模型不区分。 -/
@[legal_model] def buyerCase (s : Nat) : Case :=
  { method := .negotiation, inReview := true, bidders := [s],
    acts := [.tipOff s true true, .instructed s true true] }

theorem buyer_items (s : Nat) (who : Contest.Participant) :
    buyerSideBreaches (buyerCase s) =
      [.colluded (.access true true), .colluded (.instructed true)] ∧
    ∀ x ∈ buyerSideBreaches (buyerCase s), Contest.track who x = .integrity :=
  ⟨rfl, buyer_side_integrity _ who⟩

/-- 同一集团成员共用保证金账户但未查明"按该组织要求协同参加"：第37条第（六）项视为串通，
    投标无效；第74条第（四）项不成立，不处罚。 -/
theorem group_without_direction :
    let c : Case := { method := .publicTender, inReview := true, bidders := [1, 2, 3],
                      acts := [.orgDirected [1, 2] true false true],
                      links := [⟨.sameBondAccount, [1, 2], true⟩] }
    effect c none 1 = ⟨true, true, false, false, false, false⟩ ∧
    effect c none 3 = ⟨false, false, false, false, false, false⟩ := by
  decide +kernel

/-- 第74条第（三）项"协商报价"已在评标中查明，但报价并不呈规律性差异，也无第37条
    其他事实：仍处罚并投标无效（MOF87-036）。反过来，报价呈规律性差异而未查明协商的，
    只按第37条投标无效。 -/
theorem quotes_two_ways :
    let agreed : Case := { method := .publicTender, inReview := true, bidders := [1, 2, 3],
                           acts := [.concertedContent [1, 2] true] }
    let pattern : Case := { method := .publicTender, inReview := true, bidders := [1, 2, 3],
                            links := [⟨.patternedQuotes, [1, 2], true⟩] }
    effect agreed none 1 = ⟨true, true, false, false, true, false⟩ ∧
    effect pattern none 1 = ⟨true, true, false, false, false, false⟩ := by
  decide +kernel

end RuleGauge.Collusion

/-! ## 法源与可执行判断

同一条款下的函数按定义顺序列出。联合适用的其他条款见 supporting 及逐条核对表。
-/
namespace RuleGauge.Sources.Collusion.Scope

@[legal_model] def ruleMOF87037 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-mof87" "政府采购货物和服务招标投标管理办法", "2017-10-01", 37, "条文"⟩,
      "有下列情形之一的，视为投标人串通投标，其投标无效：（一）不同投标人的投标文件由同一单位或者个人编制；（二）不同投标人委托同一单位或者个人办理投标事宜；（三）不同投标人的投标文件载明的项目管理成员或者联系人员为同一人；（四）不同投标人的投标文件异常一致或者投标报价呈规律性差异；（五）不同投标人的投标文件相互混装；（六）不同投标人的投标保证金从同一单位或者个人的账户转出。"⟩
    methods := [.literal, .systematic]
    conclusion := "六项（第四项两支）客观事实对不同投标人视为串通、投标无效且不需证明意思联络、只及于同处事实的投标人、仅适用招标、与不足三家衔接"
    scopeNote := "六项事实及“异常”“规律性”为外部认定，不得用相似度替代；仅因本条投标无效的中标人其中标结果效力三部规范未直接规定" }
  @RuleGauge.Collusion.deemedOnly

@[legal_model] def ruleGPR074 := CnLaw.LegalModel.mk
  {
    source := ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", 74, "条文"⟩,
      "有下列情形之一的，属于恶意串通，对供应商依照政府采购法第七十七条第一款的规定追究法律责任，对采购人、采购代理机构及其工作人员依照政府采购法第七十二条的规定追究法律责任：（一）供应商直接或者间接从采购人或者采购代理机构处获得其他供应商的相关情况并修改其投标文件或者响应文件；（二）供应商按照采购人或者采购代理机构的授意撤换、修改投标文件或者响应文件；（三）供应商之间协商报价、技术方案等投标文件或者响应文件的实质性内容；（四）属于同一集团、协会、商会等组织成员的供应商按照该组织要求协同参加政府采购活动；（五）供应商之间事先约定由某一特定供应商中标、成交；（六）供应商之间商定部分供应商放弃参加政府采购活动或者放弃中标、成交；（七）供应商与采购人或者采购代理机构之间、供应商相互之间，为谋求特定供应商中标、成交或者排斥其他供应商的其他串通行为。"⟩
    methods := [.literal, .systematic]
    conclusion := "七项恶意串通的要件、供应商依GPL-077与采购人一方依GPL-072分流、与第37条视为串通的范围对照"
    scopeNote := "各项要件（获得并修改、授意、协商、按组织要求、事先约定、商定、谋求目的）的证据认定为外部输入；第（一）项“间接”获得时采购人一方是否须知情未另设要件" }
  @RuleGauge.Collusion.buyerCase

end RuleGauge.Sources.Collusion.Scope
