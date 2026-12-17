import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Generated.CivilCommercial.PrivateFundRegulation

/-!
# 私募基金向合格投资者募集、投资者人数上限与禁止承诺保本保收益

《私募投资基金监督管理条例》（国务院令第 762 号，2023-07-03 公布，2023-09-01 施行）
第 18 条第 1 款、第 20 条；《中华人民共和国证券投资基金法》（2015 年修正）第 87 条第 1 款。
条例文本：国家法律法规数据库 https://flk.npc.gov.cn/detail?id=ff80818188c8b06b01898afbf07b6a96

合格投资者身份、是否为他人代持、是否向不特定对象宣传推介等事实，
均由调用方事先核定后作为输入；未核定的事实以 undetermined 输入并保留未定结果。
投资者人数按条例第 18 条第 1 款的“累计”口径，以已核定的累计投资者人数输入；
穿透核查和合并计算由外部完成。
第 18 条第 1 款所称“法律规定的人数”，对非公开募集基金即基金法第 87 条第 1 款
的二百人；公司、合伙企业形式的人数限制另由相关法律规定，本模块以参数 cap 表示。
本模块不处理合格投资者的具体标准（第 18 条第 3 款授权证监会规定），
也不处理第 19 条适当性匹配。
-/
namespace CnLaw.Semantics.CivilCommercial.PrivateFunds.Fundraising

open CnLaw CnLaw.Organization

/-- 条例相关条文在骨架中均为现行有效，生效日为 2023-09-01。 -/
@[legal_auxiliary "核对生成骨架中的生效日与条文效力状态，不是法律判断。"]
theorem sources_live :
    CnLaw.Generated.PrivateFundRegulation.statute.effectiveDate = "2023-09-01" ∧
    [CnLaw.Generated.PrivateFundRegulation.sec_18,
     CnLaw.Generated.PrivateFundRegulation.sec_20].all (fun s => s.status == .inForce) = true := by
  decide

/-! ## 法源 -/

@[legal_source] def reg18p1 : LawSource.SourceText where
  provision := ⟨.pending "private_fund_regulation" "私募投资基金监督管理条例", "2023-09-01", 18, "1"⟩
  quotation := "私募基金应当向合格投资者募集或者转让，单只私募基金的投资者累计不得超过法律规定的人数。私募基金管理人不得采取为单一融资项目设立多只私募基金等方式，突破法律规定的人数限制；不得采取将私募基金份额或者收益权进行拆分转让等方式，降低合格投资者标准。"

@[legal_source] def reg20p1 : LawSource.SourceText where
  provision := ⟨.pending "private_fund_regulation" "私募投资基金监督管理条例", "2023-09-01", 20, "1"⟩
  quotation := "私募基金不得向合格投资者以外的单位和个人募集或者转让；不得向为他人代持的投资者募集或者转让；不得通过报刊、电台、电视台、互联网等大众传播媒介，电话、短信、即时通讯工具、电子邮件、传单，或者讲座、报告会、分析会等方式向不特定对象宣传推介；不得以虚假、片面、夸大等方式宣传推介；不得以私募基金托管人名义宣传推介；不得向投资者承诺投资本金不受损失或者承诺最低收益。"

@[legal_source] def fundLaw87p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_018", "2015-04-24", 87, "1"⟩
  quotation := "非公开募集基金应当向合格投资者募集，合格投资者累计不得超过二百人。"

/-! ## 输入 -/

/-- 单只私募基金的一次募集或转让情形，各项事实均已核定或明示未定。 -/
@[legal_model] structure Offering where
  /-- 累计投资者人数。 -/
  investors : Nat
  /-- 是否存在合格投资者以外的单位或个人参与募集或受让。 -/
  nonQualified : FactStatus
  /-- 是否存在为他人代持的投资者。 -/
  nomineeHolder : FactStatus
  /-- 是否向不特定对象宣传推介。 -/
  publicPromotion : FactStatus
  /-- 是否以虚假、片面、夸大等方式宣传推介。 -/
  misleadingPromotion : FactStatus
  /-- 是否以私募基金托管人名义宣传推介。 -/
  custodianNamePromotion : FactStatus
  /-- 是否向投资者承诺投资本金不受损失或者承诺最低收益。 -/
  guaranteePromise : FactStatus
  deriving DecidableEq, Repr

/-- 基金法第 87 条第 1 款：非公开募集基金的合格投资者累计不得超过二百人。 -/
@[legal_model] def statutoryCap : Nat := 200

@[legal_model] def statutoryCapBinding :=
  LegalModel.mk
    { source := fundLaw87p1, methods := [.literal]
      conclusion := "非公开募集基金的合格投资者累计不得超过二百人，二百人本身不超限。"
      scopeNote := "只给出人数上限，不判断合格投资者资格。" }
    statutoryCap

/-! ## 第 18 条第 1 款 -/

/-- 第 18 条第 1 款的人数条件：累计不超过上限，上限本身不违规。 -/
@[legal_model] def withinCap (cap : Nat) (o : Offering) : FactStatus :=
  .ofBool (decide (o.investors ≤ cap))

/-- 第 18 条第 1 款：只向合格投资者募集或转让，且累计人数不超过法律规定的人数。 -/
@[legal_model] def art18Compliant (cap : Nat) (o : Offering) : FactStatus :=
  o.nonQualified.not.and (withinCap cap o)

@[legal_model] def art18Binding :=
  LegalModel.mk
    { source := reg18p1, methods := [.literal, .systematic]
      supporting := [⟨fundLaw87p1, .relatedProvision, "非公开募集基金的二百人累计上限。"⟩]
      conclusion := "只向合格投资者募集或转让，且累计投资者不超过法律规定的人数。"
      assumptions := ["人数上限本身合规；累计口径由外部核定。"]
      externalFacts := ["累计投资者人数、是否有合格投资者以外的人参与。"]
      scopeNote := "不处理第 18 条第 1 款后半句的规避人数限制和降低合格投资者标准的方式。" }
    (withinCap, art18Compliant)

theorem art18_iff (cap : Nat) (o : Offering) :
    art18Compliant cap o = .established ↔
      o.nonQualified = .negated ∧ o.investors ≤ cap := by
  unfold art18Compliant withinCap
  cases o.nonQualified <;> by_cases h : o.investors ≤ cap <;>
    simp [h, FactStatus.not, FactStatus.and, FactStatus.ofBool]

/-- 全部投资者合格、人数恰为上限时，人数条件成立。 -/
theorem cap_inclusive (cap : Nat) (o : Offering) (hq : o.nonQualified = .negated)
    (hn : o.investors = cap) : art18Compliant cap o = .established := by
  rw [art18_iff]; exact ⟨hq, by omega⟩

/-- 人数比上限多一人时，即使全部投资者合格，也不符合第 18 条第 1 款。 -/
theorem cap_exceeded (cap : Nat) (o : Offering) (hn : o.investors = cap + 1) :
    art18Compliant cap o = .negated := by
  have hw : withinCap cap o = .negated := by
    simp [withinCap, hn, FactStatus.ofBool, show ¬ (cap + 1 ≤ cap) by omega]
  unfold art18Compliant
  rw [hw]
  cases o.nonQualified <;> rfl

/-- 合格投资者以外的人参与时，即使人数未超限，也不符合第 18 条第 1 款。 -/
theorem nonQualified_fails (cap : Nat) (o : Offering) (hq : o.nonQualified = .established) :
    art18Compliant cap o = .negated := by
  simp [art18Compliant, hq, FactStatus.not, FactStatus.and]

/-! ## 第 20 条 -/

/-- 第 20 条所列禁止情形之一出现，即为违反第 20 条。 -/
@[legal_model] def art20Violation (o : Offering) : FactStatus :=
  o.nonQualified.or o.nomineeHolder |>.or o.publicPromotion |>.or o.misleadingPromotion
    |>.or o.custodianNamePromotion |>.or o.guaranteePromise

@[legal_model] def art20Binding :=
  LegalModel.mk
    { source := reg20p1, methods := [.literal]
      supporting := [⟨reg18p1, .relatedProvision, "第 18 条第 1 款同样要求只向合格投资者募集或转让。"⟩]
      conclusion := "六项禁止情形任一出现即违反第 20 条；全部排除才不违反。"
      externalFacts := ["各项募集对象、代持、宣传推介方式和收益承诺事实。"]
      scopeNote := "不处理第 32 条第（三）项在提供、报送信息时的同类禁止。" }
    art20Violation

theorem art20_iff (o : Offering) :
    art20Violation o = .established ↔
      o.nonQualified = .established ∨ o.nomineeHolder = .established ∨
      o.publicPromotion = .established ∨ o.misleadingPromotion = .established ∨
      o.custodianNamePromotion = .established ∨ o.guaranteePromise = .established := by
  simp only [art20Violation]
  cases o.nonQualified <;> cases o.nomineeHolder <;> cases o.publicPromotion <;>
    cases o.misleadingPromotion <;> cases o.custodianNamePromotion <;>
    cases o.guaranteePromise <;> decide

/-- 承诺保本或最低收益本身即违反第 20 条，与投资者是否合格、人数是否超限无关。 -/
theorem guarantee_violates (o : Offering) (h : o.guaranteePromise = .established) :
    art20Violation o = .established := by
  rw [art20_iff]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-! ## 合并 -/

/-- 合规募集：满足第 18 条第 1 款，且不存在第 20 条所列禁止情形。 -/
@[legal_model] def compliant (cap : Nat) (o : Offering) : FactStatus :=
  (art18Compliant cap o).and (art20Violation o).not

@[legal_model] def compliantBinding :=
  LegalModel.mk
    { source := reg18p1, methods := [.literal, .systematic]
      supporting := [⟨reg20p1, .relatedProvision, "第 20 条所列募集禁止情形。"⟩,
        ⟨fundLaw87p1, .relatedProvision, "非公开募集基金的二百人累计上限。"⟩]
      conclusion := "合规募集须满足第 18 条第 1 款，且排除第 20 条全部禁止情形。"
      scopeNote := "不判断罚则适用和个案责任。" }
    compliant

theorem compliant_iff (cap : Nat) (o : Offering) :
    compliant cap o = .established ↔
      o.nonQualified = .negated ∧ o.investors ≤ cap ∧ o.nomineeHolder = .negated ∧
      o.publicPromotion = .negated ∧ o.misleadingPromotion = .negated ∧
      o.custodianNamePromotion = .negated ∧ o.guaranteePromise = .negated := by
  simp only [compliant, FactStatus.and_eq_established_iff, art18_iff]
  simp only [art20Violation]
  cases o.nonQualified <;> cases o.nomineeHolder <;> cases o.publicPromotion <;>
    cases o.misleadingPromotion <;> cases o.custodianNamePromotion <;>
    cases o.guaranteePromise <;>
    simp_all [FactStatus.not, FactStatus.or]

/-! ## 边界见证 -/

/-- 二百人边界：基金法第 87 条第 1 款口径下，200 人符合人数条件，201 人不符合。 -/
theorem statutory_cap_boundary :
    withinCap statutoryCap ⟨200, .negated, .negated, .negated, .negated, .negated, .negated⟩ = .established ∧
    withinCap statutoryCap ⟨201, .negated, .negated, .negated, .negated, .negated, .negated⟩ = .negated := by
  decide

/-- 见证：200 名合格投资者且无第 20 条禁止情形，合规。 -/
theorem compliant_witness :
    compliant statutoryCap ⟨200, .negated, .negated, .negated, .negated, .negated, .negated⟩ = .established := by
  decide

/-- 见证：全部为合格投资者且只有 10 人，但承诺最低收益，仍违反第 20 条，不合规。 -/
theorem guarantee_witness :
    art18Compliant statutoryCap ⟨10, .negated, .negated, .negated, .negated, .negated, .established⟩ = .established ∧
    compliant statutoryCap ⟨10, .negated, .negated, .negated, .negated, .negated, .established⟩ = .negated := by
  decide

/-- 见证：合格投资者以外的人参与时，同时不符合第 18 条第 1 款并违反第 20 条。 -/
theorem non_qualified_witness :
    art18Compliant statutoryCap ⟨10, .established, .negated, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art20Violation ⟨10, .established, .negated, .negated, .negated, .negated, .negated⟩ = .established := by
  decide

/-- 见证：代持事实未定时，第 20 条违反判断保留未定。 -/
theorem nominee_unknown_witness :
    art20Violation ⟨10, .negated, .undetermined, .negated, .negated, .negated, .negated⟩ = .undetermined := by
  decide

end CnLaw.Semantics.CivilCommercial.PrivateFunds.Fundraising
