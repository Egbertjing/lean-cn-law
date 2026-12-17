import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国进出口商品检验法》目录检验与监督复验
2021-04-29 第五次修正施行。第3、8条查机构及委托，第5条查免检与禁令，
第19、22、25至27条查抽查、验证、加施和复验。实施条例按2026-08-15版单列。
按同一批货物、同一事项取证。否定只表示所问条件不成立，不推导放行或免责。
-/

namespace CnLaw.Semantics.Economic.ImportExportInspection.Supervision
open CnLaw CnLaw.Organization

/-- 仅汇总指定范围内的三值证据。 -/
@[legal_auxiliary "对任意有限列表折叠三值析取，不规定法律范围"]
private def anyFact {α : Type} (xs : List α) (f : α → FactStatus) : FactStatus :=
  xs.foldr (fun x acc => (f x).or acc) .negated

@[legal_model, legal_non_action] inductive Inspector where
  | agency -- 商检机构
  | other -- 依法设立的检验机构
  deriving DecidableEq, Repr

@[legal_model] def inspectors : LegalModel (List Inspector) :=
  ⟨{ source := ⟨⟨.registered "cn_05_008", "2021-04-29", 3, "1"⟩,
        "商检机构和依法设立的检验机构（以下称其他检验机构）"⟩
     methods := [.literal]
     conclusion := "明列商检机构、依法设立的检验机构，按各自身份核对。"
     scopeNote := "只查实施检验的主体类别，具体项目权限另查。" },
   [.agency, .other]⟩

@[legal_model] def inspectorsTerms : LegalModel.EnumerationMapping inspectors :=
  { entries := [("商检机构", [.agency]), ("依法设立的检验机构", [.other])] }

@[legal_model] def inspectionSubject : LegalModel ((Inspector → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_008", "2021-04-29", 3, "1"⟩,
        "商检机构和依法设立的检验机构（以下称其他检验机构），依法对进出口商品实施检验。"⟩
     methods := [.literal]
     conclusion := "两类机构均在主体范围内，不要求兼具两种身份。"
     scopeNote := "依法设立由外部核定，不附加原商检许可。" },
   anyFact inspectors.expected⟩

theorem subject_iff (f : Inspector → FactStatus) :
    inspectionSubject.expected f = .established ↔
      f .agency = .established ∨ f .other = .established := by
  change ((f .agency).or ((f .other).or .negated)) = _ ↔ _
  cases f .agency <;> cases f .other <;> decide

@[legal_model, legal_non_action] inductive Principal where
  | party -- 对外贸易关系人
  | foreign -- 外国检验机构
  deriving DecidableEq, Repr

@[legal_model] def principals : LegalModel (List Principal) :=
  ⟨{ source := ⟨⟨.registered "cn_05_008", "2021-04-29", 8, "1"⟩,
        "对外贸易关系人或者外国检验机构"⟩
     methods := [.literal]
     conclusion := "明列对外贸易关系人、外国检验机构，按各自身份核对。"
     scopeNote := "仅指检验鉴定的委托来源。" },
   [.party, .foreign]⟩

@[legal_model] def principalsTerms : LegalModel.EnumerationMapping principals :=
  { entries := [("对外贸易关系人", [.party]), ("外国检验机构", [.foreign])] }

@[legal_model] def mandate :
    LegalModel ((Inspector → FactStatus) → (Principal → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_008", "2021-04-29", 8, "1"⟩,
        "其他检验机构可以接受对外贸易关系人或者外国检验机构的委托，办理进出口商品检验鉴定业务。"⟩
     supporting := [⟨inspectionSubject.reading.source, .relatedProvision, "其他检验机构的定义。"⟩]
     methods := [.literal, .systematic]
     conclusion := "核定其他检验机构后，查至少一类主体提出委托。"
     scopeNote := "主体不符或未核时，本条受托判断未定。不能推出已接受委托。"
     externalFacts := ["机构身份及两类委托来源。"] },
   fun who offers => if who .other = .established then anyFact principals.expected offers
                     else .undetermined⟩

theorem mandate_iff (f : Inspector → FactStatus) (g : Principal → FactStatus) :
    mandate.expected f g = .established ↔ f .other = .established ∧
      (g .party = .established ∨ g .foreign = .established) := by
  change (if f .other = .established then (g .party).or ((g .foreign).or .negated)
          else FactStatus.undetermined) = _ ↔ _
  cases f .other <;> cases g .party <;> cases g .foreign <;> decide

/-! ## 目录商品的申请免检与禁令 -/

@[legal_model, legal_non_action] inductive Applicant where
  | consignee -- 收货人
  | sender -- 发货人
  | producer -- 生产企业
  deriving DecidableEq, Repr

@[legal_model] def ruleApplicants : LegalModel (List Applicant) :=
  ⟨{ source := ⟨⟨.pending "import-export-inspection-rules-2026" "中华人民共和国进出口商品检验法实施条例",
        "2026-08-15", 6, "2"⟩, "由收货人、发货人或者生产企业申请"⟩
     methods := [.literal]
     conclusion := "明列收货人、发货人、生产企业，按各自身份核对。"
     scopeNote := "实施条例第6条第2款的申请主体。" },
   [.consignee, .sender, .producer]⟩

@[legal_model] def ruleApplicantsTerms : LegalModel.EnumerationMapping ruleApplicants :=
  { entries := [("收货人", [.consignee]), ("发货人", [.sender]), ("生产企业", [.producer])] }

@[legal_model] def lawApplicants : LegalModel (List Applicant) :=
  ⟨{ source := ⟨⟨.registered "cn_05_008", "2021-04-29", 5, "3"⟩,
        "由收货人或者发货人申请"⟩
     methods := [.literal]
     conclusion := "明列收货人、发货人，按各自身份核对。"
     scopeNote := "仅列本法第5条第3款明示的申请主体。" },
   [.consignee, .sender]⟩

@[legal_model] def lawApplicantsTerms : LegalModel.EnumerationMapping lawApplicants :=
  { entries := [("收货人", [.consignee]), ("发货人", [.sender])] }

/-- 依次核对法律、条例明列的免检路径。批准指本次申请经法定机关审查批准。 -/
@[legal_model] def exemption :
    LegalModel (FactStatus → FactStatus → (Applicant → FactStatus) → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_008", "2021-04-29", 5, "3"⟩,
        "本条第一款规定的进出口商品，其中符合国家规定的免予检验条件的，由收货人或者发货人申请，经国家商检部门审查批准，可以免予检验。"⟩
     supporting := [⟨⟨⟨.registered "cn_05_008", "2021-04-29", 5, "1"⟩,
        "列入目录的进出口商品，由商检机构实施检验。"⟩, .relatedProvision, "限目录商品。"⟩,
       ⟨⟨⟨.pending "import-export-inspection-rules-2026" "中华人民共和国进出口商品检验法实施条例",
        "2026-08-15", 6, "2"⟩, "列入目录的进出口商品符合国家规定的免予检验条件的，由收货人、发货人或者生产企业申请，经海关总署审查批准，出入境检验检疫机构免予检验。"⟩, .companionNorm, "条例另列生产企业。"⟩]
     methods := [.literal, .systematic]
     conclusion := "分别检查列目、符合国家条件、明列主体提出申请以及审查批准。"
     scopeNote := "输出两组要件的符合性，均不直接认定个案免检效力。"
     externalFacts := ["列目、国家条件、各身份申请事实、对该申请的批准。"] },
   fun listed eligible applied approved =>
     let common := (listed.and eligible).and approved
     (common.and (anyFact lawApplicants.expected applied),
      common.and (anyFact ruleApplicants.expected applied))⟩

theorem exemption_iff (l e a : FactStatus) (f : Applicant → FactStatus) :
    (exemption.expected l e f a).1 = .established ↔
      ((l = .established ∧ e = .established) ∧ a = .established) ∧
      (f .consignee = .established ∨ f .sender = .established) := by
  change (((l.and e).and a).and ((f .consignee).or ((f .sender).or .negated))) = _ ↔ _
  simp only [FactStatus.and_eq_established_iff]
  apply and_congr_right
  intro _
  cases f .consignee <;> cases f .sender <;> decide

/-- 仅生产企业申请时，条例路径仍随审批事实变化。 -/
theorem producer_only (a : FactStatus) :
    exemption.expected .established .established
      (fun x => if x = .producer then .established else .negated) a = (.negated, a) := by
  cases a <;> decide

/-- 两项分别询问同一检验状态若用于进口销售使用、出口时是否触发本款禁令。
豁免取实际适用状态。合格蕴含已检，已知未检却称合格时，拒绝据此判断。 -/
@[legal_model] def bars :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_008", "2021-04-29", 5, "2"⟩,
        "前款规定的进口商品未经检验的，不准销售、使用；前款规定的出口商品未经检验合格的，不准出口。"⟩
     supporting := [⟨⟨⟨.registered "cn_05_008", "2021-04-29", 5, "1"⟩,
        "列入目录的进出口商品，由商检机构实施检验。"⟩, .relatedProvision, "目录范围。"⟩,
       ⟨exemption.reading.source, .relatedProvision, "核实免检是否已生效。"⟩]
     methods := [.literal, .systematic]
     conclusion := "列目且未获免检时，进口查未经检验，出口查未经检验合格。"
     scopeNote := "只核本款。已检不合格的处置、特别检验规定及处罚另核。"
     externalFacts := ["列目、实际免检、已经检验、已检验合格。"] },
   fun listed exempt inspected passed =>
     if inspected = .negated ∧ passed = .established then (.undetermined, .undetermined)
     else
       let applies := listed.and exempt.not
       let uninspected := if passed = .established then FactStatus.negated else inspected.not
       let notPassed := if inspected = .negated then FactStatus.established else passed.not
       (applies.and uninspected, applies.and notPassed)⟩

theorem failed_inspection (l e : FactStatus) :
    bars.expected l e .established .negated = (.negated, l.and e.not) := by
  cases l <;> cases e <;> decide

theorem no_inspection (e : FactStatus) :
    bars.expected .established e .negated .negated = (e.not, e.not) := by
  cases e <;> decide

theorem contradictory_pass (l e : FactStatus) :
    bars.expected l e .negated .established = (.undetermined, .undetermined) := by
  cases l <;> cases e <;> decide

example : bars.expected .established .negated .negated .undetermined =
    (.established, .established) := by decide

example : bars.expected .established .negated .undetermined .established =
    (.negated, .negated) := by decide

/-! ## 两项抽查依据与验证管理 -/

@[legal_model] def ordinarySpot : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_008", "2021-04-29", 19, "1"⟩,
        "商检机构对本法规定必须经商检机构检验的进出口商品以外的进出口商品，根据国家规定实施抽查检验。"⟩
     methods := [.literal]
     conclusion := "商检机构对本法强制商检范围以外的商品根据国家规定抽查。"
     scopeNote := "不把未列目直接等同于本法强制商检范围以外。"
     externalFacts := ["本法是否要求商检机构检验、是否符合国家抽查规定。"] },
   fun mandatory prescribed => mandatory.not.and prescribed⟩

theorem ordinary_iff (m p : FactStatus) :
    ordinarySpot.expected m p = .established ↔ m = .negated ∧ p = .established := by
  cases m <;> cases p <;> decide

/-- 分别查对其他机构业务的监督和对其所检商品的抽查权限。 -/
@[legal_model] def oversight :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_008", "2021-04-29", 22, "1"⟩,
        "国家商检部门和商检机构依法对其他检验机构的进出口商品检验鉴定业务活动进行监督，可以对其检验的商品抽查检验。"⟩
     supporting := [⟨inspectionSubject.reading.source, .relatedProvision, "其他检验机构的范围。"⟩]
     methods := [.literal, .systematic]
     conclusion := "国家商检部门或商检机构监督其他检验机构的检验鉴定业务，商品须经其检验才进入该抽查范围。"
     scopeNote := "机关身份不符时保留未定。可抽查不表示必须抽查。"
     externalFacts := ["监督机关适格、所查活动属于其他检验机构的进出口商品检验鉴定业务、该商品由该机构实际检验。"] },
   fun competent business examined =>
     if competent = .established then (business, business.and examined)
     else (.undetermined, .undetermined)⟩

theorem distinct_spot_bases (p b i : FactStatus) :
    ordinarySpot.expected .established p = .negated ∧
    ((oversight.expected .established b i).2 = .established ↔
      b = .established ∧ i = .established) := by
  cases p <;> cases b <;> cases i <;> decide

example (i : FactStatus) :
    oversight.expected .negated .established i = (.undetermined, .undetermined) := by rfl

/-- 商检机构查验单证及核对证货两步是否均已完成。分别按法律和条例范围作答。 -/
@[legal_model] def verification :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_008", "2021-04-29", 25, "1"⟩,
        "商检机构依照本法对实施许可制度的进出口商品实行验证管理，查验单证，核对证货是否相符。"⟩
     supporting := [⟨⟨⟨.pending "import-export-inspection-rules-2026" "中华人民共和国进出口商品检验法实施条例",
        "2026-08-15", 10, "1"⟩, "出入境检验检疫机构依照商检法的规定，对实施许可制度和国家规定必须经过认证的进出口商品实行验证管理，查验单证，核对证货是否相符。"⟩, .companionNorm, "条例并列强制认证商品。"⟩]
     methods := [.literal, .systematic]
     conclusion := "许可制度商品须查单证并核对证货，条例另及国家规定必须经过认证的商品。"
     scopeNote := "只问是否属于所列范围且已完成两步，不判证货相符。"
     externalFacts := ["适用许可制度、国家强制认证、已查验单证、已核对证货。"] },
   fun licensed certified checked compared =>
     let done := checked.and compared
     (licensed.and done, (licensed.or certified).and done)⟩

theorem verification_iff (l c d g : FactStatus) :
    (verification.expected l c d g).1 = .established ↔
      l = .established ∧ d = .established ∧ g = .established := by
  change l.and (d.and g) = _ ↔ _
  simp only [FactStatus.and_eq_established_iff]

theorem certification_only (d g : FactStatus) :
    verification.expected .negated .established d g = (.negated, d.and g) := by
  cases d <;> cases g <;> decide

/-! ## 加施与事后保护 -/

@[legal_model, legal_non_action] inductive Device where
  | mark -- 商检标志
  | seal -- 封识
  deriving DecidableEq, Repr

@[legal_model] def devices : LegalModel (List Device) :=
  ⟨{ source := ⟨⟨.registered "cn_05_008", "2021-04-29", 26, "1"⟩,
        "商检标志或者封识"⟩
     methods := [.literal]
     conclusion := "明列商检标志、封识，按各自身份核对。"
     scopeNote := "仅列可以加施的两类对象。" },
   [.mark, .seal]⟩

@[legal_model] def devicesTerms : LegalModel.EnumerationMapping devices :=
  { entries := [("商检标志", [.mark]), ("封识", [.seal])] }

@[legal_model] def affixing : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_008", "2021-04-29", 26, "1"⟩,
        "商检机构根据需要，对检验合格的进出口商品，可以加施商检标志或者封识。"⟩
     methods := [.literal]
     conclusion := "检验合格且有需要时，商检机构可以加施标志或封识。"
     scopeNote := "不认定已经加施。"
     externalFacts := ["检验合格、加施需要。"] },
   fun passed needed => passed.and needed⟩

theorem choices_iff (p n : FactStatus) :
    affixing.expected p n = .established ↔ p = .established ∧ n = .established := by
  exact FactStatus.and_eq_established_iff p n

@[legal_model] def interference :
    LegalModel ((Device → FactStatus) → (Device → FactStatus) → (Device → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "import-export-inspection-rules-2026" "中华人民共和国进出口商品检验法实施条例",
        "2026-08-15", 52, "1"⟩, "擅自调换、损毁出入境检验检疫机构加施的商检标志、封识的，由出入境检验检疫机构处5万元以下罚款。"⟩
     supporting := [⟨affixing.reading.source, .relatedProvision, "核对加施对象。"⟩]
     methods := [.literal, .systematic]
     conclusion := "查机构实际加施及擅自调换、擅自损毁之一，不用可加施代替已加施。"
     scopeNote := "仅查行为要件，不裁罚。调换样品或商品另查条例第47条。"
     externalFacts := ["所查标志或封识的加施来源及两种擅自行为。"] },
   fun official swapped damaged =>
     anyFact devices.expected fun x => (official x).and ((swapped x).or (damaged x))⟩

theorem interference_iff (o s d : Device → FactStatus) :
    interference.expected o s d = .established ↔
      ∃ x, o x = .established ∧ (s x = .established ∨ d x = .established) := by
  have either (a b : FactStatus) :
      a.or b = .established ↔ a = .established ∨ b = .established := by
    cases a <;> cases b <;> decide
  let hit := fun x => (o x).and ((s x).or (d x))
  change (hit .mark).or ((hit .seal).or .negated) = _ ↔ _
  simp only [hit, either, FactStatus.and_eq_established_iff]
  constructor
  · rintro (h | h | h)
    · exact ⟨.mark, h⟩
    · exact ⟨.seal, h⟩
    · contradiction
  · rintro ⟨x, h⟩
    cases x
    · exact .inl h
    · exact .inr (.inl h)

example : interference.expected
    (fun x => .ofBool (decide (x = .mark))) (fun _ => .negated)
    (fun x => .ofBool (decide (x = .seal))) = .negated := by decide

/-! ## 复验申请。总日数从收到检验结果起算，中止日数只计依法核定的期间。 -/

@[legal_model] def inTime : LegalModel (Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "import-export-inspection-rules-2026" "中华人民共和国进出口商品检验法实施条例",
        "2026-08-15", 35, "1"⟩, "进出口商品的报检人对出入境检验检疫机构作出的检验结果有异议的，可以自收到检验结果之日起15日内，向作出检验结果的出入境检验检疫机构或者其上级出入境检验检疫机构以至海关总署申请复验，受理复验的出入境检验检疫机构或者海关总署应当自收到复验申请之日起60日内作出复验结论。技术复杂，不能在规定期限内作出复验结论的，经本机构负责人批准，可以适当延长，但是延长期限最多不超过30日。"⟩
     supporting := [⟨⟨⟨.pending "commodity-reinspection-2018" "进出口商品复验办法",
         "2018-07-01", 6, "2"⟩,
         "因不可抗力或者其他正当理由不能申请复验的，申请期限中止。从中止的原因消除之日起，申请期限继续计算。"⟩,
         .companionNorm, "原因消除后继续累计，中止前的日数保留。"⟩]
     methods := [.literal, .systematic]
     conclusion := "收到检验结果后依法计入的申请期间不超过15日，含第15日。"
     scopeNote := "仅判断申请期限。日历和顺延另核，缺值或中止日数超过总日数时未定。"
     externalFacts := ["申请时自收到结果起的总日数、其中因法定事由不能申请的中止日数。"] },
   fun elapsed paused => match elapsed, paused with
     | some t, some p => if p ≤ t then .ofBool (decide (t ≤ p + 15)) else .undetermined
     | _, _ => .undetermined⟩

theorem time_iff (t p : Nat) :
    inTime.expected (some t) (some p) = .established ↔ p ≤ t ∧ t - p ≤ 15 := by
  change (if p ≤ t then FactStatus.ofBool (decide (t ≤ p + 15)) else .undetermined) = _ ↔ _
  split
  · by_cases h : t ≤ p + 15
    · rw [decide_eq_true h]
      exact iff_of_true rfl (by omega)
    · rw [decide_eq_false h]
      exact iff_of_false (by decide) (by omega)
  · exact iff_of_false (by decide) (by omega)

theorem inconsistent_time (t p : Nat) (h : t < p) :
    inTime.expected (some t) (some p) = .undetermined := by
  change (if p ≤ t then FactStatus.ofBool (decide (t ≤ p + 15)) else .undetermined) = _
  rw [ite_eq_right (by omega)]

theorem missing_time (d : Option Nat) :
    inTime.expected none d = .undetermined ∧ inTime.expected d none = .undetermined := by
  cases d <;> exact ⟨rfl, rfl⟩

/-- 第一项单查时限。第二项限报检人对商检机构检验结果有异议的复验申请。 -/
@[legal_model] def reinspection :
    LegalModel (FactStatus → FactStatus → Option Nat → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_008", "2021-04-29", 27, "1"⟩,
        "进出口商品的报检人对商检机构作出的检验结果有异议的，可以向原商检机构或者其上级商检机构以至国家商检部门申请复验，由受理复验的商检机构或者国家商检部门及时作出复验结论。"⟩
     supporting := [⟨inTime.reading.source, .companionNorm, "申请期限由条例规定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "报检人对商检机构检验结果有异议时联查申请期限。"
     scopeNote := "非报检人或身份未核时第二项未定，不判申请去向、次数、材料或受理。"
     externalFacts := ["报检人身份、对该检验结果的异议、申请总日数和中止日数。"] },
   fun reporter objection t p =>
     let timely := inTime.expected t p
     (timely, if reporter = .established then objection.and timely else .undetermined)⟩

theorem application_iff (r o : FactStatus) (t p : Nat) :
    (reinspection.expected r o (some t) (some p)).2 = .established ↔
      r = .established ∧ o = .established ∧ p ≤ t ∧ t - p ≤ 15 := by
  change (if r = .established then o.and (inTime.expected (some t) (some p))
          else .undetermined) = _ ↔ _
  split <;> simp_all [FactStatus.and_eq_established_iff, time_iff]

theorem deadline_edges (p : Nat) :
    inTime.expected (some p) (some p) = .established ∧
    inTime.expected (some (p + 14)) (some p) = .established ∧
    inTime.expected (some (p + 15)) (some p) = .established ∧
    inTime.expected (some (p + 16)) (some p) = .negated := by
  refine ⟨(time_iff _ _).2 (by omega), (time_iff _ _).2 (by omega),
    (time_iff _ _).2 (by omega), ?_⟩
  change (if p ≤ p + 16 then FactStatus.ofBool (decide (p + 16 ≤ p + 15))
          else .undetermined) = _
  rw [ite_eq_left (by omega), decide_eq_false (by omega)]
  rfl

example : reinspection.expected .negated .established (some 16) (some 1) =
    (.established, .undetermined) := by decide

-- 防止修法移位后把复验误引为救济条文，或将条例的期限、行为要件挂到法律下。
example :
    [inspectors.reading.source, inspectionSubject.reading.source, principals.reading.source,
     mandate.reading.source, lawApplicants.reading.source, exemption.reading.source,
     bars.reading.source, ordinarySpot.reading.source, oversight.reading.source,
     verification.reading.source, devices.reading.source, affixing.reading.source,
     reinspection.reading.source].map (fun s => s.provision.article) =
      [3, 3, 8, 8, 5, 5, 5, 19, 22, 25, 26, 26, 27] := by decide

example :
    [ruleApplicants.reading.source, interference.reading.source, inTime.reading.source].map
      (fun s => s.provision.article) = [6, 52, 35] ∧
    (exemption.reading.supporting ++ bars.reading.supporting ++
      verification.reading.supporting ++ inTime.reading.supporting).map
      (fun s => s.source.provision.article) = [5, 6, 5, 5, 10, 6] := by decide


end CnLaw.Semantics.Economic.ImportExportInspection.Supervision
