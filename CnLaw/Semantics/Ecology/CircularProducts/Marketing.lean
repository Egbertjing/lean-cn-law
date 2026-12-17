import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国循环经济促进法》包装设计、回收与再销售
2018-10-26 修正施行。https://www.mee.gov.cn/ywgz/fgbz/fl/201811/t20181114_673624.shtml

第19、37、38条核对设计、市场和处理活动。第39、40条区分交售去向和销售要求，
第56条另查缺标销售及后续责任。每次查同一对象、同一环节，事实分肯定、否定、未核。
否定只针对所问条件。未确认主体时不作个案归责。
-/

namespace CnLaw.Semantics.Ecology.CircularProducts.Marketing
open CnLaw CnLaw.Organization

/-- 两项分别是设计时未执行标准、过度包装已造成所列任一后果。 -/
@[legal_model] def packaging :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_015", "2018-10-26"⟩ 19 "3"
       "设计产品包装物应当执行产品包装标准，防止过度包装造成资源浪费和环境污染。"
     methods := [.literal]
     conclusion := "在设计环节即须执行标准。分别查防范对象中是否已有损害，无须等损害发生再核标准。"
     scopeNote := "后项只是风险实现的事实提示，不据此认定标准违反或处罚。"
     externalFacts := ["产品包装物设计、执行标准、过度包装及由此导致的资源浪费、环境污染。"] },
   fun design standard excessive waste pollution =>
     (design.and standard.not, excessive.and (waste.or pollution))⟩

theorem standard_independent (e w p : FactStatus) :
    (packaging.expected .established .negated e w p).1 = .established ∧
    (packaging.expected .established .undetermined e w p).1 = .undetermined := by
  exact ⟨rfl, rfl⟩

theorem packaging_risk (d s e w p : FactStatus) :
    (packaging.expected d s e w p).2 = .established ↔
      e = .established ∧ (w = .established ∨ p = .established) := by
  have either : w.or p = .established ↔ w = .established ∨ p = .established := by
    cases w <;> cases p <;> decide
  simp only [packaging, FactStatus.and_eq_established_iff, either]

example : packaging.expected .established .negated .negated .negated .negated =
    (.established, .negated) := by decide

/-- 废物回收交易市场明列的合规领域。 -/
@[legal_model, legal_non_action] inductive Domain where
  | environment | safety | fire
  deriving DecidableEq, Repr

@[legal_model] def domains : LegalModel (List Domain) :=
  ⟨{ source := .inEdition ⟨"cn_07_015", "2018-10-26"⟩ 37 "3"
       "废物回收交易市场应当符合国家环境保护、安全和消防等规定。"
     methods := [.literal]
     conclusion := "三类规定均须检查。"
     scopeNote := "仅列明文领域，等字所含其他规定另核。" },
   [.environment, .safety, .fire]⟩

@[legal_model] def domainTerms : LegalModel.EnumerationMapping domains :=
  { entries := [("环境保护", [.environment]), ("安全", [.safety]), ("消防", [.fire])] }

@[legal_model] def market :
    LegalModel (FactStatus → (Domain → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := domains.reading.source
     methods := [.literal]
     conclusion := "核实市场身份后，明列领域与其余适用规定累计审查。"
     scopeNote := "未证实属于废物回收交易市场时，不判断其合规。"
     externalFacts := ["市场性质、各领域符合情况、其余适用规定均满足或查明无其余要求。"] },
   fun covered meets rest =>
     if covered = .established then (FactStatus.all (domains.expected.map meets)).and rest
     else .undetermined⟩

theorem market_iff (c r : FactStatus) (f : Domain → FactStatus) :
    market.expected c f r = .established ↔ c = .established ∧
      (f .environment = .established ∧ f .safety = .established ∧ f .fire = .established) ∧
      r = .established := by
  cases c <;> simp [market, domains, FactStatus.all_eq_established_iff, FactStatus.and_eq_established_iff]

theorem market_open (c : FactStatus) :
    market.expected c (fun _ => .established) .undetermined = .undetermined := by
  cases c <;> rfl

/-- 第38条明列的特定产品，机动车船按原文合列。 -/
@[legal_model, legal_non_action] inductive Waste where
  | electronics | scrappedVehiclesAndVessels | tyres | leadAcidBatteries
  deriving DecidableEq, Repr

@[legal_model] def products : LegalModel (List Waste) :=
  ⟨{ source := .inEdition ⟨"cn_07_015", "2018-10-26"⟩ 38 "1"
       "废电器电子产品、报废机动车船、废轮胎、废铅酸电池等特定产品"
     methods := [.literal]
     conclusion := "任一明列类别足以确定属于特定产品。"
     scopeNote := "不把其他废物一概纳入或排除。" },
   [.electronics, .scrappedVehiclesAndVessels, .tyres, .leadAcidBatteries]⟩

@[legal_model] def productTerms : LegalModel.EnumerationMapping products :=
  { entries := [("废电器电子产品", [.electronics]), ("报废机动车船", [.scrappedVehiclesAndVessels]),
                ("废轮胎", [.tyres]), ("废铅酸电池", [.leadAcidBatteries])] }

/-- 分别返回转引义务的触发和触发后两类规范均获遵守的状态。 -/
@[legal_model] def treatment :
    LegalModel ((Waste → FactStatus) → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_015", "2018-10-26"⟩ 38 "1"
       "对废电器电子产品、报废机动车船、废轮胎、废铅酸电池等特定产品进行拆解或者再利用，应当符合有关法律、行政法规的规定。"
     methods := [.literal]
     conclusion := "对象符合明列或另有特定产品依据，拆解、再利用任一即须遵守两类有关规范。"
     scopeNote := "不自行认定具体许可或把再生利用直接等同于再利用。"
     externalFacts := ["各类归属、其他特定产品依据、拆解、再利用、有关法律和行政法规各自的遵守情况。"] },
   fun isKind other dismantle reuse laws regulations =>
     let named := (FactStatus.all (products.expected.map fun k => (isKind k).not)).not
     let due := (named.or other).and (dismantle.or reuse)
     (due, due.and (laws.and regulations))⟩

theorem named_suffices (k : Waste) (f : Waste → FactStatus) (h : f k = .established)
    (o d u l r : FactStatus) :
    treatment.expected f o d u l r = (d.or u, (d.or u).and (l.and r)) := by
  have stop (a : FactStatus) : a.and .negated = .negated := by cases a <;> rfl
  have first (a : FactStatus) : FactStatus.negated.and a = .negated := by cases a <;> rfl
  have yes (a : FactStatus) : FactStatus.established.or a = .established := by cases a <;> rfl
  cases k <;> simp [treatment, products, FactStatus.all, h, stop, first, yes,
    show FactStatus.established.not = .negated from rfl,
    show FactStatus.negated.not = .established from rfl, FactStatus.established_and]

theorem other_products (o d u l r : FactStatus) :
    (treatment.expected (fun _ => .negated) o d u l r).2 = .established ↔
      (o = .established ∧ (d = .established ∨ u = .established)) ∧
      l = .established ∧ r = .established := by
  have eq : (treatment.expected (fun _ => .negated) o d u l r).2 =
      (o.and (d.or u)).and (l.and r) := by cases o <;> rfl
  rw [eq]
  have either : d.or u = .established ↔ d = .established ∨ u = .established := by
    cases d <;> cases u <;> decide
  simp only [FactStatus.and_eq_established_iff, either]

/-- 位置仅在相应标识存在时评价。未见标识证据时不能直接认定缺标。 -/
@[legal_model] structure Label where
  present : FactStatus
  prominent : FactStatus

/-- 依次是销售要求触发、标准和显著标识同时满足。 -/
@[legal_model] def repairedSale :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Label → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_015", "2018-10-26"⟩ 39 "1"
       "回收的电器电子产品，经过修复后销售的，必须符合再利用产品标准，并在显著位置标识为再利用产品。"
     methods := [.literal]
     conclusion := "核实回收、修复和之后的销售，标准与显著再利用标识须兼备。"
     scopeNote := "销售事实与修复先于本次销售分别取证，先销售后修复不计。"
     externalFacts := ["回收的电器电子产品、在交易前完成修复、本次销售、符合再利用产品标准、标识及位置。"] },
   fun recovered repairedBefore sold standard label =>
     let due := recovered.and (repairedBefore.and sold)
     (due, due.and (standard.and (label.present.and label.prominent)))⟩

theorem repaired_sale_iff (c r s q : FactStatus) (m : Label) :
    (repairedSale.expected c r s q m).2 = .established ↔
      (c = .established ∧ r = .established ∧ s = .established) ∧
      q = .established ∧ m.present = .established ∧ m.prominent = .established := by
  simp only [repairedSale, FactStatus.and_eq_established_iff]

/-- 交售义务及向合格对象交售的事实。 -/
@[legal_model] def transfer :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_015", "2018-10-26"⟩ 39 "2"
       "回收的电器电子产品，需要拆解和再生利用的，应当交售给具备条件的拆解企业。"
     methods := [.literal]
     conclusion := "查拆解和再生利用两项需要，再核交售及收受拆解企业的条件。"
     scopeNote := "不从未售出推定需要拆解，也不从交售推定后续处理合规。"
     externalFacts := ["回收的电器电子产品、拆解需要、再生利用需要、向拆解企业交售、该企业具备条件。"] },
   fun recovered dismantle regenerate delivered qualified =>
     let due := recovered.and (dismantle.and regenerate)
     (due, due.and (delivered.and qualified))⟩

theorem transfer_iff (c d r s q : FactStatus) :
    (transfer.expected c d r s q).2 = .established ↔
      (c = .established ∧ d = .established ∧ r = .established) ∧
      s = .established ∧ q = .established := by
  simp only [transfer, FactStatus.and_eq_established_iff]

theorem qualification_matters (q : FactStatus) :
    transfer.expected .established .established .established .established q =
      (.established, q) := by cases q <;> rfl

/-- 实际产品类别，同时作为相应标识的索引。 -/
@[legal_model, legal_non_action] inductive Kind where
  | remanufactured | refurbished
  deriving DecidableEq, Repr

@[legal_model] def kinds : LegalModel (List Kind) :=
  ⟨{ source := .inEdition ⟨"cn_07_015", "2018-10-26"⟩ 40 "2"
       "销售的再制造产品和翻新产品"
     methods := [.literal]
     conclusion := "两类产品分别核对，销售要求不以第一款支持的品种为限。"
     scopeNote := "仅列本款产品类别。" },
   [.remanufactured, .refurbished]⟩

@[legal_model] def kindTerms : LegalModel.EnumerationMapping kinds :=
  { entries := [("再制造产品", [.remanufactured]), ("翻新产品", [.refurbished])] }

/-- 按实际类别分别查明是否属于该类、是否销售、是否合标及两种标识的情况。 -/
@[legal_model] def resale :
    LegalModel (Kind → FactStatus → FactStatus → FactStatus → (Kind → Label) →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_015", "2018-10-26"⟩ 40 "2"
       "销售的再制造产品和翻新产品的质量必须符合国家规定的标准，并在显著位置标识为再制造产品或者翻新产品。"
     methods := [.literal]
     conclusion := "按产品实际类别选取相应标识，质量合标和标识显著须同时满足。"
     scopeNote := "两类逐一查询，不据其中一类的结论排除另一类。"
     externalFacts := ["归类、销售、质量符合国家规定标准、各类标识是否存在及其位置。"] },
   fun k belongs sold quality labels =>
     let due := belongs.and sold
     let mark := labels k
     (due, due.and (quality.and (mark.present.and mark.prominent)))⟩

theorem resale_iff (k : Kind) (b s q : FactStatus) (m : Kind → Label) :
    (resale.expected k b s q m).2 = .established ↔
      (b = .established ∧ s = .established) ∧ q = .established ∧
      (m k).present = .established ∧ (m k).prominent = .established := by
  simp only [resale, FactStatus.and_eq_established_iff]

/-- 第56条两项各自核对销售、产品范围和缺标事实，不在此判定已违反本法。 -/
@[legal_model] def missingReuse : LegalModel (FactStatus → FactStatus → Label → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_015", "2018-10-26"⟩ 56 "1.1"
       "（一）销售没有再利用产品标识的再利用电器电子产品的；"
     methods := [.literal]
     conclusion := "本项核对再利用电器电子产品销售时有无再利用标识。"
     scopeNote := "不追加第39条的修复条件，不仅凭位置不显著认定没有标识。"
     externalFacts := ["销售、再利用电器电子产品属性、标识存在情况。"] },
   fun sold electronic label => sold.and (electronic.and label.present.not)⟩

@[legal_model] def saleKinds : LegalModel (List Kind) :=
  ⟨{ source := .inEdition ⟨"cn_07_015", "2018-10-26"⟩ 56 "1.2"
       "没有再制造或者翻新产品标识的再制造或者翻新产品"
     methods := [.literal]
     conclusion := "再制造与翻新任一类均纳入第二项。"
     scopeNote := "仅列对象，不认定销售事实。" },
   [.remanufactured, .refurbished]⟩

@[legal_model] def saleTerms : LegalModel.EnumerationMapping saleKinds :=
  { entries := [("再制造", [.remanufactured]), ("翻新产品", [.refurbished])] }

@[legal_model] def missingResale :
    LegalModel (Kind → FactStatus → FactStatus → (Kind → Label) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_015", "2018-10-26"⟩ 56 "1.2"
       "（二）销售没有再制造或者翻新产品标识的再制造或者翻新产品的。"
     methods := [.literal, .systematic]
     supporting := [⟨resale.reading.source, .relatedProvision, "区分本类应有的标识和另一类标识。"⟩]
     conclusion := "两种均无时可确认缺标，有本类标识时不属字面缺标，仅有异类标识时留待复核。"
     scopeNote := "逐类核对，错标是否等同缺标不作处罚判断。"
     externalFacts := ["该类产品、销售及两种标识的存在情况。"] },
   fun k belongs sold labels =>
     let absent := if (labels k).present = .established then FactStatus.negated
       else if (labels .remanufactured).present = .negated ∧
               (labels .refurbished).present = .negated then .established else .undetermined
     (belongs.and sold).and absent⟩

theorem inconspicuous_reuse (q : FactStatus) :
    (repairedSale.expected .established .established .established q
      ⟨.established, .negated⟩).2 = .negated ∧
    missingReuse.expected .established .established ⟨.established, .negated⟩ = .negated := by
  cases q <;> decide

theorem inconspicuous_resale (k : Kind) (q : FactStatus) (m : Kind → Label)
    (h : m k = ⟨.established, .negated⟩) :
    (resale.expected k .established .established q m).2 = .negated ∧
    missingResale.expected k .established .established m = .negated := by
  simp only [resale, missingResale, h, ↓reduceIte]
  cases q <;> decide

theorem wrong_label (q : FactStatus) :
    let m : Kind → Label := fun k => match k with
      | .remanufactured => ⟨.negated, .undetermined⟩
      | .refurbished => ⟨.established, .established⟩
    (resale.expected .remanufactured .established .established q m).2 = .negated ∧
    missingResale.expected .remanufactured .established .established m = .undetermined := by
  cases q <;> decide

theorem missing_iff (k : Kind) (b s : FactStatus) (m : Kind → Label) :
    missingResale.expected k b s m = .established ↔
      (b = .established ∧ s = .established) ∧
      (m .remanufactured).present = .negated ∧ (m .refurbished).present = .negated := by
  simp only [missingResale, FactStatus.and_eq_established_iff]
  cases k <;> cases (m .remanufactured).present <;>
    cases (m .refurbished).present <;> simp

/-- 同一次销售，可同时涉及两项。另查本次缺标销售违反本法的依据。 -/
@[legal_model] structure Transaction where
  sold : FactStatus
  reusedElectronics : FactStatus
  reuseLabel : Label
  belongs : Kind → FactStatus
  labels : Kind → Label

/-- 按顺序输出列举行为、责令限期改正、依法吊销、依法赔偿的条件。
后两项分别查实际程序进度和因果关系。 -/
@[legal_model] structure Consequences where
  listed : FactStatus
  correction : FactStatus
  revocation : FactStatus
  compensation : FactStatus

@[legal_model] def liability :
    LegalModel (Transaction → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      Consequences) :=
  ⟨{ source := .inEdition ⟨"cn_07_015", "2018-10-26"⟩ 56 "1"
       "违反本法规定，有下列行为之一的，由地方人民政府市场监督管理部门责令限期改正，可以处五千元以上五万元以下的罚款；逾期不改正的，依法吊销营业执照；造成损失的，依法承担赔偿责任："
     methods := [.literal, .systematic]
     supporting := [⟨missingReuse.reading.source, .relatedProvision, "第一项再利用电器电子产品。"⟩,
                    ⟨missingResale.reading.source, .relatedProvision, "第二项再制造或翻新产品。"⟩]
     conclusion := "任一列举行为且违反本法即应责令限期改正。逾期未改以实际责令为基础，赔偿另看造成损失。"
     scopeNote := "只核责任条件。主体未确认时保留行为判断。责令与逾期事实冲突时不判吊销。罚款另见既有模型。"
     externalFacts := ["交易事实、行为人系该销售者、本次缺标销售违反本法、实际责令、逾期未改、所致损失。"] },
   fun t seller violation ordered overdue loss =>
     let second := fun k => missingResale.expected k (t.belongs k) t.sold t.labels
     let listed := (missingReuse.expected t.sold t.reusedElectronics t.reuseLabel).or
       ((second .remanufactured).or (second .refurbished))
     let base := listed.and violation
     let revoke := if ordered = .negated ∧ overdue = .established then FactStatus.undetermined
       else base.and (ordered.and overdue)
     if seller = .established then ⟨listed, base, revoke, base.and loss⟩
     else ⟨listed, .undetermined, .undetermined, .undetermined⟩⟩

theorem correction_iff (t : Transaction) (v o d l : FactStatus) :
    (liability.expected t .established v o d l).correction = .established ↔
      (missingReuse.expected t.sold t.reusedElectronics t.reuseLabel = .established ∨
       missingResale.expected .remanufactured (t.belongs .remanufactured) t.sold t.labels = .established ∨
       missingResale.expected .refurbished (t.belongs .refurbished) t.sold t.labels = .established) ∧
      v = .established := by
  have either (a b : FactStatus) : a.or b = .established ↔ a = .established ∨ b = .established := by
    cases a <;> cases b <;> decide
  simp only [liability, ↓reduceIte, FactStatus.and_eq_established_iff, either]

theorem seller_unverified (t : Transaction) (a v o d l : FactStatus) (h : a ≠ .established) :
    let result := liability.expected t a v o d l
    result.correction = .undetermined ∧ result.revocation = .undetermined ∧
      result.compensation = .undetermined := by
  simp [liability, h]

theorem revocation_iff (t : Transaction) (v o d l : FactStatus) :
    let result := liability.expected t .established v o d l
    result.revocation = .established ↔
      (result.listed = .established ∧ v = .established) ∧ o = .established ∧ d = .established := by
  cases o <;> cases d <;> simp [liability, FactStatus.and_eq_established_iff]

theorem inconsistent_order (t : Transaction) (v l : FactStatus) :
    (liability.expected t .established v .negated .established l).revocation = .undetermined := by
  rfl

theorem loss_without_delay (t : Transaction) (p : FactStatus) :
    let sale := { t with sold := .established, reusedElectronics := .established, reuseLabel := ⟨.negated, p⟩ }
    let result := liability.expected sale .established .established .negated .negated .established
    result.correction = .established ∧ result.revocation = .negated ∧
      result.compensation = .established := by
  have yes (a : FactStatus) : FactStatus.established.or a = .established := by cases a <;> rfl
  simp only [liability, missingReuse, show FactStatus.negated.not = .established from rfl,
    FactStatus.established_and, yes, ↓reduceIte]
  decide

-- 条号即使错移一条，计算仍可能相同。按审查顺序独立核对各模型所据的条款项。
example :
    [packaging.reading.source, domains.reading.source, market.reading.source,
     products.reading.source, treatment.reading.source, repairedSale.reading.source,
     transfer.reading.source, kinds.reading.source, resale.reading.source,
     missingReuse.reading.source, saleKinds.reading.source, missingResale.reading.source,
     liability.reading.source].map (fun s => (s.provision.article, s.provision.paragraph)) =
    [(19, "3"), (37, "3"), (37, "3"), (38, "1"), (38, "1"), (39, "1"), (39, "2"),
     (40, "2"), (40, "2"), (56, "1.1"), (56, "1.2"), (56, "1.2"), (56, "1")] := by decide

end CnLaw.Semantics.Ecology.CircularProducts.Marketing
