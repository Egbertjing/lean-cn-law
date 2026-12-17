import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国农产品质量安全法》从产地到监督复检
2022-09-02 修订，2023-01-01 施行。第21、27、29、34、37、39、47、51条选段。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_f5a0c2c6c3724a6aad91645043b012ce.html

按同一产品、同一环节核对。事实矛盾时将争议输入记为未定。否定仅针对所问条件。
期限输入由外部按相应起点核算，保存期用已满公历年，工作日不换成自然日。
-/

namespace CnLaw.Semantics.AgriProductQuality.SafetyControls
open CnLaw CnLaw.Organization

/-- 同一行为涉及的特定产品或其生产基地。 -/
@[legal_model, legal_action] inductive Activity where
  | plant | raise | fish | gather | establishBase
  deriving DecidableEq

@[legal_model] def activities : LegalModel (List Activity) :=
  ⟨{ source := .inEdition ⟨"cn_05_038", "2022-09-02"⟩ 21 "2"
       "任何单位和个人不得在特定农产品禁止生产区域种植、养殖、捕捞、采集特定农产品和建立特定农产品生产基地。"
     methods := [.literal]
     conclusion := "逐项列出四类生产活动和建立基地，后者无需已有收成。"
     scopeNote := "不把其他产品的基地列入。" },
   [.plant, .raise, .fish, .gather, .establishBase]⟩

@[legal_model] def activityTerms : LegalModel.EnumerationMapping activities :=
  { entries := [("种植", [.plant]), ("养殖", [.raise]), ("捕捞", [.fish]),
                ("采集", [.gather]), ("建立特定农产品生产基地", [.establishBase])] }

@[legal_model] def actionMeaning : LegalModel (Activity → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := activities.reading.source
     methods := [.literal]
     conclusion := "前四项抽象为开展活动，建基地为设立。具体行为仍按原词区分。"
     scopeNote := "不由抽象动作扩大禁令。" },
   fun a => if a = .establishBase then [.establish] else [.conduct]⟩

/-- 按每一项行为取证，未核定的行为不排除已查明的另一项。 -/
@[legal_model] def zoneBan :
    LegalModel (FactStatus → FactStatus → (Activity → FactStatus) → FactStatus) :=
  ⟨{ source := activities.reading.source
     methods := [.literal, .systematic]
     conclusion := "区域和产品须同时对应，列举行为各自足以触发禁令。"
     scopeNote := "划定建议本身不证明禁区已实施，不计算处罚。"
     supporting := [⟨activities.reading.source.atPosition 21 "1"
       "报本级人民政府批准后实施。", .relatedProvision, "区分建议和实施。"⟩]
     externalFacts := ["已实施区域内的位置、禁产产品对应性、各行为是否发生。"] },
   fun inside product acts =>
     (inside.and product).and (activities.expected.foldr (fun a rest => (acts a).or rest) .negated)⟩

@[legal_auxiliary "三值析取的逻辑展开"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem zone_iff (z p : FactStatus) (f : Activity → FactStatus) :
    zoneBan.expected z p f = .established ↔
      (z = .established ∧ p = .established) ∧
      (f .plant = .established ∨ f .raise = .established ∨ f .fish = .established ∨
       f .gather = .established ∨ f .establishBase = .established) := by
  simp [zoneBan, activities, FactStatus.and_eq_established_iff, either]

/-- 每次按生产环节的一种已核身份判断，收购身份另查。 -/
@[legal_model, legal_non_action] inductive Producer where
  | enterprise | cooperative | service | household
  deriving DecidableEq

@[legal_model] def keepers : LegalModel (List Producer) :=
  ⟨{ source := activities.reading.source.atPosition 27 "1"
       "农产品生产企业、农民专业合作社、农业社会化服务组织应当建立农产品生产记录"
     methods := [.literal]
     conclusion := "三类主体均须建档，包括提供农业社会化服务的组织。"
     scopeNote := "只核建档主体，记录内容另查。" },
   [.enterprise, .cooperative, .service]⟩

@[legal_model] def keeperTerms : LegalModel.EnumerationMapping keepers :=
  { entries := [("农产品生产企业", [.enterprise]), ("农民专业合作社", [.cooperative]),
                ("农业社会化服务组织", [.service])] }

/-- 第一项只看保存期，第二项查明列主体终止保存时是否不足期。 -/
@[legal_model] def retention :
    LegalModel (Option Producer → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := activities.reading.source.atPosition 27 "2" "农产品生产记录应当至少保存二年。"
     methods := [.literal, .systematic]
     conclusion := "至少含满二年。其他主体的记录也可比较时长，不据此判其违反强制建档义务。"
     supporting := [⟨keepers.reading.source, .relatedProvision, "强制建档主体。"⟩,
       ⟨activities.reading.source.atPosition 27 "3" "国家鼓励其他农产品生产者建立农产品生产记录。",
         .relatedProvision, "鼓励建档与强制建档分开。"⟩]
     scopeNote := "不判断起算事件或仍在保存中的记录是否违规。"
     externalFacts := ["身份及终止保存时连续保存已满的公历年数，缺证用空值。"] },
   fun who years =>
     let enough := match years with
       | none => FactStatus.undetermined
       | some n => FactStatus.ofBool (decide (2 ≤ n))
     (enough, match who with
       | some p => if p ∈ keepers.expected then enough.not else .undetermined
       | none => .undetermined)⟩

theorem retention_short_iff (who : Option Producer) (n : Nat) :
    (retention.expected who (some n)).2 = .established ↔
      (who = some .enterprise ∨ who = some .cooperative ∨ who = some .service) ∧ n < 2 := by
  cases who with
  | none => simp [retention]
  | some p =>
    by_cases h : 2 ≤ n <;> cases p <;>
      simp [retention, keepers, h, FactStatus.ofBool, FactStatus.not] <;> omega

theorem years_boundary (p : Option Producer) :
    (retention.expected p (some 1)).1 = .negated ∧
    (retention.expected p (some 2)).1 = .established ∧
    (retention.expected p (some 3)).1 = .established ∧
    retention.expected p none = (.undetermined, .undetermined) := by
  cases p with
  | none => decide
  | some p => cases p <;> decide

theorem outside_keepers (n : Option Nat) :
    (retention.expected none n).2 = .undetermined ∧
    (retention.expected (some .household) n).2 = .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 使用禁物和违反适用间隔期分别输出，不能相互抵销。 -/
@[legal_model] def inputs :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := activities.reading.source.atPosition 29 "2"
       "禁止在农产品生产经营过程中使用国家禁止使用的农业投入品以及其他有毒有害物质。"
     methods := [.literal, .systematic]
     supporting := [⟨activities.reading.source.atPosition 29 "1"
       "严格执行农业投入品使用安全间隔期或者休药期的规定", .relatedProvision, "另核适用期间。"⟩]
     conclusion := "任一类禁物的使用独立触发禁令，适用期间未满另列。"
     scopeNote := "限已核定的农产品生产经营者在生产经营过程中，不推定统一天数。"
     externalFacts := ["使用禁用投入品、使用其他有毒有害物质、有适用期间、该期间已满。"] },
   fun banned toxic applies elapsed => (banned.or toxic, applies.and elapsed.not)⟩

theorem input_risks (b t a e : FactStatus) :
    inputs.expected b t a e = (.established, .established) ↔
      (b = .established ∨ t = .established) ∧ a = .established ∧ e = .negated := by
  simp only [inputs, Prod.mk.injEq, either, FactStatus.and_eq_established_iff]
  cases e <;> simp [FactStatus.not]

theorem expiry_no_cure (a e : FactStatus) :
    (inputs.expected .established .undetermined a e).1 = .established := by rfl

/-- 第34条自行检测或委托检测的主体。 -/
@[legal_model] def testers : LegalModel (List Producer) :=
  ⟨{ source := activities.reading.source.atPosition 34 "2"
       "农产品生产企业、农民专业合作社应当根据质量安全控制要求自行或者委托检测机构对农产品质量安全进行检测"
     methods := [.literal]
     conclusion := "两类主体负检测义务。"
     scopeNote := "不把第27条的服务组织自动纳入。" },
   [.enterprise, .cooperative]⟩

@[legal_model] def testerTerms : LegalModel.EnumerationMapping testers :=
  { entries := [("农产品生产企业", [.enterprise]), ("农民专业合作社", [.cooperative])] }

/-- 第一项核两种检测途径。第二项核经检测不达标后未及时管控或仍销售的事实。 -/
@[legal_model] def productionTest :
    LegalModel (Option Producer → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := activities.reading.source.atPosition 34 "2"
       "经检测不符合农产品质量安全标准的农产品，应当及时采取管控措施，且不得销售。"
     methods := [.literal]
     supporting := [⟨testers.reading.source, .relatedProvision, "检测主体及两种途径。"⟩]
     conclusion := "检测途径任一满足即可。即使前项未证实，另有检测证实不达标时仍须管控并禁售。"
     scopeNote := "后项只判断产品处置事实，不判销售许可或责任归属。"
     externalFacts := ["身份、按要求自检、按要求委托检测、经检测确认产品不达标、及时管控、其后销售。"] },
   fun who own delegated failed controlled sold =>
     (match who with
      | some p => if p ∈ testers.expected then own.or delegated else .undetermined
      | none => .undetermined, failed.and (controlled.not.or sold))⟩

theorem test_routes (who : Option Producer) (o d f c s : FactStatus) :
    ((productionTest.expected who o d f c s).1 = .established ↔
      (who = some .enterprise ∨ who = some .cooperative) ∧
      (o = .established ∨ d = .established)) ∧
    (productionTest.expected none o d f c s).1 = .undetermined := by
  cases who with
  | none => simp [productionTest]
  | some p => cases p <;> simp [productionTest, testers, either]

theorem failed_response (p : Option Producer) (o d f c s : FactStatus) :
    (productionTest.expected p o d f c s).2 = .established ↔
      f = .established ∧ (c = .negated ∨ s = .established) := by
  simp only [productionTest, FactStatus.and_eq_established_iff, either]
  cases c <;> simp [FactStatus.not]

/-- 分查检测安排和发现不达标后的响应。第二项问是否已发现且至少漏一项处置。 -/
@[legal_model] def market :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := activities.reading.source.atPosition 37 "1"
       "农产品批发市场应当按照规定设立或者委托检测机构，对进场销售的农产品质量安全状况进行抽查检测；发现不符合农产品质量安全标准的，应当要求销售者立即停止销售，并向所在地市场监督管理、农业农村等部门报告。"
     methods := [.literal]
     conclusion := "设立或委托还须实际抽检。发现后要求立即停售和报告须并行履行。"
     scopeNote := "限已核批发市场和进场销售产品。报告对象依所在地及适用规定外核，不封闭列举。"
     externalFacts := ["依规设立、委托、抽检、发现不达标、要求销售者立即停售、向应报部门报告。"] },
   fun own delegated sampled found stop reported =>
     ((own.or delegated).and sampled, found.and (stop.and reported).not)⟩

theorem sampling_iff (o d s f t r : FactStatus) :
    (market.expected o d s f t r).1 = .established ↔
      (o = .established ∨ d = .established) ∧ s = .established := by
  simp only [market, FactStatus.and_eq_established_iff, either]

theorem response_omission (o d s f t r : FactStatus) :
    (market.expected o d s f t r).2 = .established ↔
      f = .established ∧ (t = .negated ∨ r = .negated) := by
  simp only [market]
  cases f <;> cases t <;> cases r <;> decide

/-- 销售自产农产品时的两类强制主体，另列受鼓励的农户。 -/
@[legal_model] def issuers : LegalModel (List Producer) :=
  ⟨{ source := activities.reading.source.atPosition 39 "1"
       "农产品生产企业、农民专业合作社应当执行法律、法规的规定和国家有关强制性标准，保证其销售的农产品符合农产品质量安全标准，并根据质量安全控制、检测结果等开具承诺达标合格证"
     methods := [.literal]
     conclusion := "一般开证义务指向生产企业和合作社。"
     scopeNote := "开证依据及具体承诺内容另核。" },
   [.enterprise, .cooperative]⟩

@[legal_model] def issuerTerms : LegalModel.EnumerationMapping issuers :=
  { entries := [("农产品生产企业", [.enterprise]), ("农民专业合作社", [.cooperative])] }

@[legal_model] def encouraged : LegalModel (List Producer) :=
  ⟨{ source := activities.reading.source.atPosition 39 "1"
       "鼓励和支持农户销售农产品时开具承诺达标合格证。"
     methods := [.literal]
     conclusion := "农户作为生产者销售时列入鼓励范围。"
     scopeNote := "不覆盖另以收购者身份销售。" },
   [.household]⟩

@[legal_model] def householdTerm : LegalModel.EnumerationMapping encouraged :=
  { entries := [("农户", [.household])] }

/-- 在一般规则适用时分别输出强制开证和鼓励开证。 -/
@[legal_model] def certificate :
    LegalModel (Option Producer → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := activities.reading.source.atPosition 39 "1"
       "法律、行政法规对畜禽产品的质量安全合格证明有特别规定的，应当遵守其规定。"
     methods := [.literal, .systematic]
     supporting := [⟨issuers.reading.source, .relatedProvision, "强制开具。"⟩,
                    ⟨encouraged.reading.source, .relatedProvision, "鼓励开具。"⟩]
     conclusion := "畜禽特别规定须先核。不能排除时，个案开证要求待查。"
     scopeNote := "只核已在一般开证产品范围内的自产销售场景，不推定未开证即违法。"
     externalFacts := ["生产者身份、是否适用畜禽特别规定。"] },
   fun who special =>
     match who, special with
     | some p, .negated =>
       if p ∈ issuers.expected then (.established, .negated)
       else if p ∈ encouraged.expected then (.negated, .established)
       else (.undetermined, .undetermined)
     | _, _ => (.undetermined, .undetermined)⟩

theorem certificate_split (p : Option Producer) (s : FactStatus) :
    (certificate.expected p s = (.established, .negated) ↔
      (p = some .enterprise ∨ p = some .cooperative) ∧ s = .negated) ∧
    (certificate.expected p s = (.negated, .established) ↔
      p = some .household ∧ s = .negated) ∧
    (certificate.expected p s = (.undetermined, .undetermined) ↔
      p = none ∨ p = some .service ∨ s ≠ .negated) := by
  cases p with
  | none => cases s <;> decide
  | some p => cases p <;> cases s <;> decide

/-- 收购者的收存履行与混装或分装后销售的开证条件。 -/
@[legal_model] def repacking :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := activities.reading.source.atPosition 39 "2"
       "从事农产品收购的单位或者个人应当按照规定收取、保存承诺达标合格证或者其他质量安全合格证明，对其收购的农产品进行混装或者分装后销售的，应当按照规定开具承诺达标合格证。"
     methods := [.literal]
     conclusion := "收取与保存均须满足，收存原证明不替代混装或分装后销售时的开证。"
     scopeNote := "限已核定的收购单位或个人及同一批收购产品，适用范围另核。"
     externalFacts := ["收取适格证明、保存该证明、混装、分装、在所核包装环节之后销售。"] },
   fun received kept mixed split sold => (received.and kept, (mixed.or split).and sold)⟩

theorem buyer_iff (r k m d s : FactStatus) :
    repacking.expected r k m d s = (.established, .established) ↔
      (r = .established ∧ k = .established) ∧
      (m = .established ∨ d = .established) ∧ s = .established := by
  simp only [repacking, Prod.mk.injEq, FactStatus.and_eq_established_iff, either]

example : repacking.expected .negated .negated .negated .established .established =
    (.negated, .established) := by decide

/-- 对拟另行抽查的下级农业农村主管部门，核对上级抽查与批次同一性。 -/
@[legal_model] def duplicate :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := activities.reading.source.atPosition 47 "3"
       "上级农业农村主管部门监督抽查的同批次农产品，下级农业农村主管部门不得另行重复抽查。"
     methods := [.literal]
     conclusion := "上级监督抽查与同批次缺一不可，批发市场自行抽检不能替代前项。"
     scopeNote := "只判断重复抽查禁令的条件，不等同于复检限制或对其他抽查的授权。"
     externalFacts := ["上级已监督抽查、拟另抽产品与之同批。"] },
   fun prior same => prior.and same⟩

theorem batch_boundary (p b : FactStatus) :
    (duplicate.expected p b = .established ↔ p = .established ∧ b = .established) ∧
    (duplicate.expected p b = .undetermined ↔
      (p = .undetermined ∧ b ≠ .negated) ∨ (b = .undetermined ∧ p ≠ .negated)) := by
  cases p <;> cases b <;> decide

/-- 普通程序按收到结果之日起的工作日计，快检按收到时起的经过秒数计。
外部按已核方法提供相应单位的非负计数，有不足一秒的尾数向上取整。
第一项仅比期限，第二项再看对应主体和异议。 -/
@[legal_model] def application :
    LegalModel (FactStatus → Option Nat → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := activities.reading.source.atPosition 51 "1"
       "农产品生产经营者对监督抽查检测结果有异议的，可以自收到检测结果之日起五个工作日内，向实施农产品质量安全监督抽查的农业农村主管部门或者其上一级农业农村主管部门申请复检。"
     methods := [.literal, .systematic]
     supporting := [⟨activities.reading.source.atPosition 51 "2"
       "采用快速检测方法进行农产品质量安全监督抽查检测，被抽查人对检测结果有异议的，可以自收到检测结果时起四小时内申请复检。",
       .relatedProvision, "快检另定起点、单位和申请人。"⟩]
     conclusion := "快检适用四小时专门期限，其他监督抽查用五个工作日。内含终点。"
     scopeNote := "仅核主体、异议和时间，不判受理机关、实际受理或最终处理。"
     assumptions := ["计数零表示收到时或尚未计入首个工作日。收到前、计数冲突或缺证用空值。"]
     externalFacts := ["是否快检、对应计数、普通程序是否为农产品生产经营者或快检程序是否为被抽查人、是否有异议。"] },
   fun rapid count eligible objects =>
     let timely := match rapid, count with
       | .negated, some days => FactStatus.ofBool (decide (days ≤ 5))
       | .established, some seconds => FactStatus.ofBool (decide (seconds ≤ 14400))
       | _, _ => .undetermined
     (timely, if eligible = .established then objects.and timely else .undetermined)⟩

theorem ordinary_iff (n : Nat) (a o : FactStatus) :
    (application.expected .negated (some n) a o).2 = .established ↔
      a = .established ∧ o = .established ∧ n ≤ 5 := by
  by_cases h : n ≤ 5 <;> cases a <;> cases o <;>
    simp [application, h, FactStatus.ofBool, FactStatus.and]

theorem rapid_iff (n : Nat) (a o : FactStatus) :
    (application.expected .established (some n) a o).2 = .established ↔
      a = .established ∧ o = .established ∧ n ≤ 4 * 60 * 60 := by
  by_cases h : n ≤ 14400 <;> cases a <;> cases o <;>
    simp [application, h, FactStatus.ofBool, FactStatus.and]

theorem application_edges (a o : FactStatus) :
    (application.expected .negated (some 4) a o).1 = .established ∧
    (application.expected .negated (some 5) a o).1 = .established ∧
    (application.expected .negated (some 6) a o).1 = .negated ∧
    (application.expected .established (some 14399) a o).1 = .established ∧
    (application.expected .established (some 14400) a o).1 = .established ∧
    (application.expected .established (some 14401) a o).1 = .negated := by
  cases a <;> cases o <;> decide

theorem unresolved_application (r a o : FactStatus) (n : Option Nat) :
    (application.expected r none a o).1 = .undetermined ∧
    (application.expected .undetermined n a o).1 = .undetermined ∧
    (application.expected r n .negated o).2 = .undetermined ∧
    (application.expected r n .undetermined o).2 = .undetermined := by
  cases r <;> cases n <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- 同一机构、初检快速、复检快速，按此顺序输入。分别按末句独立和承接前句计算禁令。 -/
@[legal_model] def retest :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := activities.reading.source.atPosition 51 "2" "复检不得采用快速检测方法。"
     methods := [.literal, .systematic]
     supporting := [⟨activities.reading.source.atPosition 51 "1" "复检机构与初检机构不得为同一机构。",
                     .relatedProvision, "机构分离要求。"⟩,
       ⟨activities.reading.source.atPosition 51 "2"
          "采用快速检测方法进行农产品质量安全监督抽查检测，被抽查人对检测结果有异议的，", .relatedProvision, "本款前句明列快速初检。"⟩,
       ⟨⟨⟨.pending "moa-monitoring" "农产品质量安全监测管理办法", "2022-01-07", 30, "2"⟩,
          "复检不得采用快速检测方法。"⟩, .companionNorm, "2022年修订文本独立规定，支持一般禁用。"⟩]
     conclusion := "第一项按末句无条件限制全部复检。第二项仅测试承接快检前提的读法。同机构均禁止。"
     scopeNote := "第二项只作文本对照，不表示准许快检，不替代配套规定适用审查。"
     externalFacts := ["是否同机构、两次检测各自采用的方法。"] },
   fun same firstFast againFast => (same.or againFast, same.or (firstFast.and againFast))⟩

/-- 将两种文本读法关联同一事实和同一计算。第二种未核定，不作为个案授权。 -/
@[legal_model] def candidates :
    LegalModel (Interpretation.Candidate (FactStatus × FactStatus × FactStatus) ×
      Interpretation.Candidate (FactStatus × FactStatus × FactStatus)) :=
  ⟨{ source := retest.reading.source
     methods := [.literal, .systematic]
     supporting := retest.reading.supporting
     conclusion := "分别考察独立句义与所在款的上下文，保留支持强度差别。"
     scopeNote := "仅比较本法第51条的禁止条件。" },
   ({ id := "independent"
      provisionId := "cn_05_038#art51.2"
      methods := [.literal, .systematic]
      basis := { kind := .statutoryText, sourceTitle := "中华人民共和国农产品质量安全法",
                 scopeNote := "末句未限定初检方法，监测管理办法第30条亦单列禁令。" }
      status := .admissibleOpen
      applies := fun x => x.1 ≠ .undetermined ∧ x.2.2 ≠ .undetermined
      holds := fun x => (retest.expected x.1 x.2.1 x.2.2).1 = .established },
    { id := "context"
      provisionId := "cn_05_038#art51.2"
      methods := [.systematic]
      basis := { kind := .statutoryText, sourceTitle := "中华人民共和国农产品质量安全法",
                 scopeNote := "测试第二款首句的快速初检前提是否延伸至末句。" }
      status := .unverified
      applies := fun x => x.1 ≠ .undetermined ∧ x.2.1 ≠ .undetermined ∧ x.2.2 ≠ .undetermined
      holds := fun x => (retest.expected x.1 x.2.1 x.2.2).2 = .established })⟩

/-- 初检方法缺证时，只有独立句义仍可在其余事实已核的范围内作比较。 -/
theorem comparison_domain (s f r : FactStatus) :
    (candidates.expected.1.applies (s, f, r) ∧ ¬ candidates.expected.2.applies (s, f, r)) ↔
      s ≠ .undetermined ∧ f = .undetermined ∧ r ≠ .undetermined := by
  simp only [candidates]
  cases s <;> cases f <;> cases r <;> decide

theorem retest_bar (s f r : FactStatus) :
    (retest.expected s f r = (.established, .established) ↔
      s = .established ∨ f = .established ∧ r = .established) ∧
    (retest.expected s f r = (.established, .negated) ↔
      s = .negated ∧ f = .negated ∧ r = .established) := by
  cases s <;> cases f <;> cases r <;> decide

/-- 从收到复检样品之日起，到出具报告的工作日计数。 -/
@[legal_model] def report : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := activities.reading.source.atPosition 51 "3"
       "复检机构应当自收到复检样品之日起七个工作日内出具检测报告。"
     methods := [.literal]
     conclusion := "从收样而非收到初检结果计，七个工作日内含第七个工作日。"
     scopeNote := "只核已出具报告是否及时。"
     externalFacts := ["外核工作日计数，先后矛盾或未查明用空值。"] },
   fun days => match days with
     | some n => FactStatus.ofBool (decide (n ≤ 7))
     | none => .undetermined⟩

theorem report_iff (days : Option Nat) :
    (report.expected days = .established ↔ ∃ n, days = some n ∧ n ≤ 7) ∧
    (report.expected days = .undetermined ↔ days = none) := by
  cases days with
  | none => simp [report]
  | some n =>
    by_cases h : n ≤ 7 <;> simp [report, FactStatus.ofBool, h]

example : report.expected (some 6) = .established ∧ report.expected (some 7) = .established ∧
    report.expected (some 8) = .negated := by decide

-- 交叉引用较多，独立锁定主条及支持条的顺序，防止改错相邻条号。
example :
    ([zoneBan.reading, retention.reading, inputs.reading, productionTest.reading,
      market.reading, certificate.reading, repacking.reading, duplicate.reading,
      application.reading, retest.reading, report.reading].map fun r =>
        r.source.provision.article :: r.supporting.map fun b => b.source.provision.article) =
    [[21,21], [27,27,27], [29,29], [34,34], [37], [39,39,39], [39], [47],
     [51,51], [51,51,51,30], [51]] := by decide

example : activities.expected.map actionMeaning.expected =
    [[.conduct], [.conduct], [.conduct], [.conduct], [.establish]] := by decide

end CnLaw.Semantics.AgriProductQuality.SafetyControls
