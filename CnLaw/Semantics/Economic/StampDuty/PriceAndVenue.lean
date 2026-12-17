import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 印花税的计价替代、两类免税凭证和申报管辖
《中华人民共和国印花税法》2021-06-10 通过，2022-07-01 施行
https://jiangsu.chinatax.gov.cn/art/2021/6/10/art_23636_1288.html
-/

namespace CnLaw.Semantics.Economic.StampDuty.PriceAndVenue
open CnLaw CnLaw.Organization

/- 对于有优先顺位的金额，none 表示前提待查，some none 表示确已不能确定或确无该价，
some (some n) 表示已确定 n 分（含零）。后备金额均以整笔计税依据的分值输入。 -/

@[legal_model] def settlementBasis :
    LegalModel (Option (Option Nat) → FactStatus → Option Nat → Option Nat → Option Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_063", "2022-07-01", 6, "1"⟩,
        "应税合同、产权转移书据未列明金额的，印花税的计税依据按照实际结算的金额确定。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_05_063", "2022-07-01", 6, "2"⟩,
        "计税依据按照前款规定仍不能确定的，按照书立合同、产权转移书据时的市场价格确定；依法应当执行政府定价或者政府指导价的，按照国家有关规定确定。"⟩, .relatedProvision, "结算不能确定时依书立时市场价格或法定定价规则。"⟩]
     conclusion := "优先实际结算。确实不能确定时先分清依法执行政府定价或指导价的情形。"
     scopeNote := "限未列明金额的应税合同或产权转移书据。待查不等于不能确定。"
     externalFacts := ["实际结算的确定情况、是否依法应执行政府定价或政府指导价。",
                       "依国家有关规定核定的金额、书立时市场价格对应金额，单位为分。"] },
   fun settlement controlled regulated market =>
     match settlement with
     | none => none
     | some (some amount) => some amount
     | some none =>
       match controlled with
       | .established => regulated
       | .negated => market
       | .undetermined => none⟩

theorem settled_value_controls (n : Nat) (c : FactStatus) (g m : Option Nat) :
    settlementBasis.expected (some (some n)) c g m = some n := rfl

theorem settlement_missing (c : FactStatus) (g m : Option Nat) :
    settlementBasis.expected none c g m = none := rfl

theorem controlled_price_only (m : Nat) :
    settlementBasis.expected (some none) .established none (some m) = none ∧
    settlementBasis.expected (some none) .negated none (some m) = some m := by
  exact ⟨rfl, rfl⟩

theorem settlement_unavailable_iff (s : Option (Option Nat)) (c : FactStatus) (g m : Option Nat) :
    settlementBasis.expected s c g m = none ↔
      s = none ∨ (s = some none ∧
        (c = .undetermined ∨ (c = .established ∧ g = none) ∨ (c = .negated ∧ m = none))) := by
  match s with
  | none => simp [settlementBasis]
  | some none => cases c <;> simp [settlementBasis]
  | some (some n) => simp [settlementBasis]

example : settlementBasis.expected (some (some 0)) .negated none (some 100) = some 0 := rfl

@[legal_model] def securitiesBasis :
    LegalModel (Option (Option Nat) → Option Nat → Option Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_063", "2022-07-01", 7, "1"⟩,
        "证券交易无转让价格的，按照办理过户登记手续时该证券前一个交易日收盘价计算确定计税依据；无收盘价的，按照证券面值计算确定计税依据。"⟩
     methods := [.literal]
     conclusion := "办理过户登记手续时，先按前一个交易日收盘价。确认无收盘价才按面值。"
     scopeNote := "限无转让价格的证券交易。前一个交易日由外部核实，不按自然日前推。"
     externalFacts := ["前一交易日收盘价的确定情况及按该价核出的整笔金额、面值对应金额（分）。"] },
   fun closing face =>
     match closing with
     | none => none
     | some none => face
     | some (some amount) => some amount⟩

theorem previous_close_first (n : Nat) (f : Option Nat) :
    securitiesBasis.expected (some (some n)) f = some n := rfl

theorem face_only_without_close (f : Nat) :
    securitiesBasis.expected (some none) (some f) = some f ∧
    securitiesBasis.expected none (some f) = none := by
  exact ⟨rfl, rfl⟩

theorem valuation_missing_iff (c : Option (Option Nat)) (f : Option Nat) :
    securitiesBasis.expected c f = none ↔ c = none ∨ (c = some none ∧ f = none) := by
  match c with
  | none => simp [securitiesBasis]
  | some none => simp [securitiesBasis]
  | some (some n) => simp [securitiesBasis]

@[legal_auxiliary "识别可择一的采购标的或主管机关所在地"]
private theorem oneOfTwo (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_model] def medicalPurchase :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_063", "2022-07-01", 12, "1.7"⟩,
        "（七）非营利性医疗卫生机构采购药品或者卫生材料书立的买卖合同；"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_05_063", "2022-07-01", 12, "1"⟩,
        "下列凭证免征印花税："⟩, .relatedProvision, "列举凭证免征印花税。"⟩]
     conclusion := "合格医疗卫生机构作为采购方，药品与卫生材料任一属于本买卖合同采购标的即可。"
     scopeNote := "按同一买卖合同采购事项核对第七项，不就混合合同的其他标的作结论。"
     externalFacts := ["非营利性医疗卫生机构资格及批准或备案、该机构作为买方订立买卖合同。",
                       "采购对象是否药品、是否卫生材料。"] },
   fun eligible buyer medicines materials => eligible.and (buyer.and (medicines.or materials))⟩

theorem medical_exemption_iff (e b d m : FactStatus) :
    medicalPurchase.expected e b d m = .established ↔
      e = .established ∧ b = .established ∧ (d = .established ∨ m = .established) := by
  simp only [medicalPurchase, FactStatus.and_eq_established_iff, oneOfTwo]

theorem seller_not_buyer (e d m : FactStatus) :
    medicalPurchase.expected e .negated d m = .negated := by
  cases e <;> cases d <;> cases m <;> rfl

@[legal_model] def electronicOrder :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_063", "2022-07-01", 12, "1.8"⟩,
        "（八）个人与电子商务经营者订立的电子订单。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_05_063", "2022-07-01", 12, "1"⟩,
        "下列凭证免征印花税："⟩, .relatedProvision, "只检查第八项免税对象。"⟩]
     conclusion := "个人和电子商务经营者为同一电子订单的订立双方。"
     scopeNote := "仅核对电子订单这一免税路径，未核定其他凭证或税目。"
     externalFacts := ["一方为个人、另一方为电子商务经营者、双方订立电子订单。"] },
   fun individual operator order => individual.and (operator.and order)⟩

theorem electronic_order_iff (i o d : FactStatus) :
    electronicOrder.expected i o d = .established ↔
      i = .established ∧ o = .established ∧ d = .established := by
  simp only [electronicOrder, FactStatus.and_eq_established_iff]

theorem counterparty_unresolved (o : FactStatus) :
    electronicOrder.expected .established o .established = o := by
  cases o <;> rfl

/-- 前两个布尔值是已经核实的不动产转移与个人身份。其余参数分别核对同一候选地。 -/
@[legal_model] def domesticVenue :
    LegalModel (Bool → Bool → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_063", "2022-07-01", 13, "1"⟩,
        "纳税人为单位的，应当向其机构所在地的主管税务机关申报缴纳印花税；纳税人为个人的，应当向应税凭证书立地或者纳税人居住地的主管税务机关申报缴纳印花税。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_05_063", "2022-07-01", 13, "2"⟩,
        "不动产产权发生转移的，纳税人应当向不动产所在地的主管税务机关申报缴纳印花税。"⟩, .relatedProvision, "不动产产权转移适用专门地点。"⟩]
     conclusion := "不动产转移优先专属地点。其余凭证区分单位与个人。"
     scopeNote := "限身份与产权转移性质已核实的境内纳税人，不处理境外主体或证券交易。"
     externalFacts := ["是否转移不动产产权、是否个人纳税人。",
                       "候选主管税务机关辖区是否为不动产所在地、机构所在地、书立地、居住地。"] },
   fun realty individual site office signing residence =>
     if realty then site else if individual then signing.or residence else office⟩

theorem realty_override (i : Bool) (x o s r : FactStatus) :
    domesticVenue.expected true i x o s r = x := rfl

theorem personal_venue_iff (x o s r : FactStatus) :
    domesticVenue.expected false true x o s r = .established ↔
      s = .established ∨ r = .established := oneOfTwo s r

theorem entity_location (x o s r : FactStatus) :
    domesticVenue.expected false false x o s r = o := rfl

example : domesticVenue.expected true true .negated .negated .established .established =
    .negated := rfl

/-- 有境内代理人的扣缴分支与无境内代理人的自行申报分支。 -/
@[legal_model] def overseasRoute :
    LegalModel (FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_063", "2022-07-01", 14, "1"⟩,
        "纳税人为境外单位或者个人，在境内有代理人的，以其境内代理人为扣缴义务人；在境内没有代理人的，由纳税人自行申报缴纳印花税，具体办法由国务院税务主管部门规定。"⟩
     methods := [.literal]
     conclusion := "境内代理人扣缴与境外纳税人自行申报分别对应有、无境内代理人。"
     scopeNote := "限境外单位或个人的非证券交易应税凭证，不判定申报地点。"
     externalFacts := ["该纳税人有无境内代理人。"] },
   fun agent => (agent, agent.not)⟩

theorem agent_or_self (a : FactStatus) :
    ((overseasRoute.expected a).1 = .established ↔ a = .established) ∧
    ((overseasRoute.expected a).2 = .established ↔ a = .negated) := by
  cases a <;> decide

theorem agent_unresolved :
    overseasRoute.expected .undetermined = (.undetermined, .undetermined) := rfl

end CnLaw.Semantics.Economic.StampDuty.PriceAndVenue
