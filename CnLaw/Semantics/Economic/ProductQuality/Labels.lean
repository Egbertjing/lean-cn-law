import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 产品标识免附、包装警示与责令改正事由
《中华人民共和国产品质量法》2018-12-29 修正。
https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=66099

产品质量法第27、28、36条与第54条首段。每次核同一产品及其包装。真实性、检验合格证明、中文名称厂名厂址、规格等标注及限用日期另核并作为其他缺口输入。第54条只判断责令改正事由，停产停售、罚款和没收不在结论内。
-/

namespace CnLaw.Semantics.Economic.ProductQuality.Labels
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的条件，供下列法定替代路径使用"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "只有反面事实明确成立，才可排除相应例外"]
private theorem absent (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-- 对完全没有标识的产品核对第二款的例外。 -/
@[legal_model] def omissionAllowed :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_013", "2018-12-29", 27, "2"⟩,
        "裸装的食品和其他根据产品的特点难以附加标识的裸装产品，可以不附加产品标识。"⟩
     methods := [.literal]
     conclusion := "限裸装产品。食品及其他因特点难以附加标识的裸装产品可不附加标识。"
     scopeNote := "仅核本款免附标识事由，已附标识的真实性另审。"
     externalFacts := ["是否裸装、是否为食品、是否因产品特点难以附加标识。"] },
   fun unpacked food difficult => unpacked.and (food.or difficult)⟩

theorem omission_iff (u f d : FactStatus) :
    omissionAllowed.expected u f d = .established ↔
    u = .established ∧ (f = .established ∨ d = .established) := by
  simp only [omissionAllowed, FactStatus.and_eq_established_iff, either]

theorem unpacked_difference (d : FactStatus) :
    omissionAllowed.expected .established .established d = .established ∧
    omissionAllowed.expected .established .negated d = d := by
  cases d <;> exact ⟨rfl, rfl⟩

/-- 已有标识时，仅核第三项中事先告知和第五项的警示。 -/
@[legal_model] structure Notice where
  advanceRequired : FactStatus
  onOuterPackage : FactStatus
  materialsBeforehand : FactStatus
  easilyDamaged : FactStatus
  safetyRisk : FactStatus
  warningSign : FactStatus
  chineseWarning : FactStatus

@[legal_model] def noticeGap :
    LegalModel (Notice → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_013", "2018-12-29", 27, "1.3"⟩,
        "（三）根据产品的特点和使用要求，需要标明产品规格、等级、所含主要成份的名称和含量的，用中文相应予以标明；需要事先让消费者知晓的，应当在外包装上标明，或者预先向消费者提供有关资料；"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_05_013", "2018-12-29", 27, "1.5"⟩,
        "（五）使用不当，容易造成产品本身损坏或者可能危及人身、财产安全的产品，应当有警示标志或者中文警示说明。"⟩, .relatedProvision, "使用不当的损害风险与警示方式。"⟩]
     conclusion := "应事先告知而两种方式均欠缺，或者使用不当有法定风险而两类警示均欠缺，成立相应标识缺口。"
     scopeNote := "仅核第三项后段和第五项。预先提供资料只作为事先告知的替代方式，中文规格等标注另核。"
     externalFacts := ["有无事先告知要求、外包装标明或事前提供资料。",
       "使用不当是否易损坏产品或可能危及人身财产安全、警示标志或中文警示说明是否合规。"] },
   fun x =>
     (x.advanceRequired.and (x.onOuterPackage.or x.materialsBeforehand).not).or
       ((x.easilyDamaged.or x.safetyRisk).and (x.warningSign.or x.chineseWarning).not)⟩

theorem gap_iff (x : Notice) :
    noticeGap.expected x = .established ↔
    (x.advanceRequired = .established ∧ x.onOuterPackage = .negated ∧
      x.materialsBeforehand = .negated) ∨
    ((x.easilyDamaged = .established ∨ x.safetyRisk = .established) ∧
      x.warningSign = .negated ∧ x.chineseWarning = .negated) := by
  simp only [noticeGap, either, FactStatus.and_eq_established_iff, absent, FactStatus.or_eq_negated_iff]

theorem advance_not_warning (s : FactStatus) :
    noticeGap.expected ⟨.established, .negated, .established, .established, s,
      .negated, .negated⟩ = .established :=
  (gap_iff _).mpr (.inr ⟨.inl rfl, rfl, rfl⟩)

theorem alternative_warning (damage risk : FactStatus) :
    noticeGap.expected ⟨.established, .negated, .established, damage, risk,
      .negated, .established⟩ = .negated := by
  cases damage <;> cases risk <;> rfl

/-- present 为产品或包装实际附有标识。otherGap 限已附标识的真实性及其余要求。 -/
@[legal_model] structure LabelFacts where
  present : FactStatus
  unpacked : FactStatus
  food : FactStatus
  difficult : FactStatus
  notice : Notice
  otherGap : FactStatus

@[legal_model] def labelGap :
    LegalModel (LabelFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_013", "2018-12-29", 27, "1"⟩,
        "产品或者其包装上的标识必须真实，并符合下列要求："⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_05_013", "2018-12-29", 27, "2"⟩,
        "裸装的食品和其他根据产品的特点难以附加标识的裸装产品，可以不附加产品标识。"⟩, .relatedProvision, "仅允许特定裸装产品不附标识。"⟩,
       ⟨⟨⟨.registered "cn_05_013", "2018-12-29", 27, "1.1"⟩,
        "（一）有产品质量检验合格证明；"⟩, .relatedProvision, "检验合格证明。"⟩,
       ⟨⟨⟨.registered "cn_05_013", "2018-12-29", 27, "1.2"⟩,
        "（二）有中文标明的产品名称、生产厂厂名和厂址；"⟩, .relatedProvision, "中文名称、厂名、厂址。"⟩,
       ⟨⟨⟨.registered "cn_05_013", "2018-12-29", 27, "1.3"⟩,
        "（三）根据产品的特点和使用要求，需要标明产品规格、等级、所含主要成份的名称和含量的，用中文相应予以标明；需要事先让消费者知晓的，应当在外包装上标明，或者预先向消费者提供有关资料；"⟩, .relatedProvision, "特定标注与事先告知。"⟩,
       ⟨⟨⟨.registered "cn_05_013", "2018-12-29", 27, "1.4"⟩,
        "（四）限期使用的产品，应当在显著位置清晰地标明生产日期和安全使用期或者失效日期；"⟩, .relatedProvision, "限期使用产品的日期标注。"⟩,
       ⟨⟨⟨.registered "cn_05_013", "2018-12-29", 27, "1.5"⟩,
        "（五）使用不当，容易造成产品本身损坏或者可能危及人身、财产安全的产品，应当有警示标志或者中文警示说明。"⟩, .relatedProvision, "警示义务。"⟩]
     conclusion := "未附标识且不适用免附事由，或已附标识存在相应缺口，构成本条标识不符。"
     scopeNote := "未附标识时忽略已有标识的内容输入。是否已附不明时不据单一分支认定违反。"
     externalFacts := ["是否有标识，免附条件及事先告知、警示事实。",
       "其他缺口包括真实性、第一二项、第三项前段与第四项经外部核验后的缺失或不合规。"] },
   fun x =>
     (x.present.not.and (omissionAllowed.expected x.unpacked x.food x.difficult).not).or
       (x.present.and ((noticeGap.expected x.notice).or x.otherGap))⟩

theorem missing_label (x : LabelFacts) :
    labelGap.expected { x with present := .negated } =
    (omissionAllowed.expected x.unpacked x.food x.difficult).not := by
  simp only [labelGap, FactStatus.established_and, show FactStatus.negated.not = .established by rfl]
  cases (omissionAllowed.expected x.unpacked x.food x.difficult).not <;> rfl

theorem existing_label (x : LabelFacts) :
    labelGap.expected { x with present := .established } =
      (noticeGap.expected x.notice).or x.otherGap := by
  simp only [labelGap, FactStatus.established_and]
  cases (noticeGap.expected x.notice).or x.otherGap <;> rfl

/-- 包装条件的核对与产品标识的核对相互独立。 -/
@[legal_model] def packaging :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_013", "2018-12-29", 28, "1"⟩,
        "易碎、易燃、易爆、有毒、有腐蚀性、有放射性等危险物品以及储运中不能倒置和其他有特殊要求的产品，其包装质量必须符合相应要求，依照国家有关规定作出警示标志或者中文警示说明，标明储运注意事项。"⟩
     methods := [.literal]
     conclusion := "危险物品、不能倒置或有其他特殊要求的产品须满足包装质量、警示和储运注意事项三方面要求。"
     scopeNote := "输出本条包装缺口，不据此断定第二十七条的标识缺口。"
     externalFacts := ["危险性、储运不能倒置和其他特殊要求。",
       "包装质量、国家规定的警示标志或中文警示说明、储运注意事项的标注。"] },
   fun dangerous upright special quality sign chinese precautions =>
     (dangerous.or (upright.or special)).and
       (quality.and ((sign.or chinese).and precautions)).not⟩

theorem packaging_iff (d u s q w c p : FactStatus) :
    packaging.expected d u s q w c p = .established ↔
    (d = .established ∨ u = .established ∨ s = .established) ∧
    (q = .negated ∨ (w = .negated ∧ c = .negated) ∨ p = .negated) := by
  have fails (a b : FactStatus) : a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    cases a <;> cases b <;> decide
  simp only [packaging, FactStatus.and_eq_established_iff, either, absent, fails,
    FactStatus.or_eq_negated_iff]

theorem upright_needs_precautions (w c : FactStatus) :
    packaging.expected .negated .established .negated .established w c .negated = .established :=
  (packaging_iff ..).mpr ⟨.inr (.inl rfl), .inr (.inr rfl)⟩

@[legal_model] def sellerGap :
    LegalModel (FactStatus → LabelFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_013", "2018-12-29", 36, "1"⟩,
        "销售者销售的产品的标识应当符合本法第二十七条的规定。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_05_013", "2018-12-29", 27, "1"⟩,
        "产品或者其包装上的标识必须真实，并符合下列要求："⟩, .relatedProvision, "销售产品的标识要求。"⟩,
       ⟨⟨⟨.registered "cn_05_013", "2018-12-29", 27, "2"⟩,
        "裸装的食品和其他根据产品的特点难以附加标识的裸装产品，可以不附加产品标识。"⟩, .relatedProvision, "免附标识事由随同转引。"⟩]
     conclusion := "销售者销售该产品且标识不符合第二十七条的，存在本条缺口。"
     scopeNote := "核同一销售者同一产品，销售事实未明不推定已售。"
     externalFacts := ["销售事实及标识核验输入。"] },
   fun sold x => sold.and (labelGap.expected x)⟩

theorem seller_iff (sold : FactStatus) (x : LabelFacts) :
    sellerGap.expected sold x = .established ↔
    sold = .established ∧ labelGap.expected x = .established := by
  exact FactStatus.and_eq_established_iff _ _

theorem seller_exemption (x : LabelFacts) :
    sellerGap.expected .established
      { x with present := .negated, unpacked := .established, food := .established } = .negated := by
  simp only [sellerGap, FactStatus.established_and]
  rfl

@[legal_model] def correction :
    LegalModel (LabelFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_013", "2018-12-29", 54, "1"⟩,
        "产品标识不符合本法第二十七条规定的，责令改正；有包装的产品标识不符合本法第二十七条第（四）项、第（五）项规定，情节严重的，责令停止生产、销售，并处违法生产、销售产品货值金额百分之三十以下的罚款；有违法所得的，并处没收违法所得。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_05_013", "2018-12-29", 27, "1"⟩,
        "产品或者其包装上的标识必须真实，并符合下列要求："⟩, .relatedProvision, "标识不符合规定的核验入口。"⟩,
       ⟨⟨⟨.registered "cn_05_013", "2018-12-29", 27, "2"⟩,
        "裸装的食品和其他根据产品的特点难以附加标识的裸装产品，可以不附加产品标识。"⟩, .relatedProvision, "免附标识事由。"⟩]
     conclusion := "本条首段责令改正的标识事由取第二十七条不符。"
     scopeNote := "只核责令改正事由。停产停售、罚款及没收另核。"
     externalFacts := ["标识及其例外事实，按第二十七条模型输入。"] },
   fun x => labelGap.expected x⟩

theorem seller_implies_correction (sold : FactStatus) (x : LabelFacts)
    (h : sellerGap.expected sold x = .established) :
    correction.expected x = .established := (seller_iff sold x).mp h |>.2

theorem packaged_without_label (x : LabelFacts) :
    correction.expected { x with present := .negated, unpacked := .negated } = .established := by
  simp only [correction]
  rfl

theorem storage_gap_alone (x : LabelFacts) (h : labelGap.expected x = .negated) :
    packaging.expected .negated .established .negated .established
      .established .negated .negated = .established ∧ correction.expected x = .negated :=
  ⟨upright_needs_precautions .., h⟩

end CnLaw.Semantics.Economic.ProductQuality.Labels
