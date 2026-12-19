import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国铁路法》运输安排、交付与无人领取
2015-04-24 第二次修正并施行。第15、16、19至22条的分项判断。
https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=6948

每次核一票、一个阶段。天数由外部按各自起算事件核定，缺证用 none。
否定只表示该项触发条件不成立。第17、18条的赔偿额和免责另见 LossCompensation。
-/

namespace CnLaw.Semantics.Economic.Railway.Delivery
open CnLaw CnLaw.Organization
open FactStatus

@[legal_model] def priority : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_009", "2015-04-24"⟩ 15 "2"
       "对抢险救灾物资和国家规定需要优先运输的其他物资，应予优先运输。"
     methods := [.literal]
     conclusion := "抢险救灾和国家规定的其他优先事由各自足以触发优先运输。"
     scopeNote := "只查货物运输计划中的优先义务，不决定两批优先物资的先后。"
     externalFacts := ["抢险救灾用途、其他国家优先规定的适用。"] },
   fun relief designated => relief.or designated⟩

@[legal_model] def inclusion : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_009", "2015-04-24"⟩ 15 "3"
       "地方铁路运输的物资需要经由国家铁路运输的，其运输计划应当纳入国家铁路的运输计划。"
     methods := [.literal]
     conclusion := "地方铁路运输且需经国家铁路运输，计划才须依本款纳入。"
     scopeNote := "只判断本款纳入事由。"
     externalFacts := ["地方铁路运输及必经国家铁路的事实。"] },
   fun localRail viaNational => localRail.and viaNational⟩

/-- 纳入国家计划不依赖物资的优先性，反向也不成立。 -/
theorem independent_plans (other via : FactStatus) :
    (priority.expected .negated .negated, inclusion.expected .established .established) =
      (.negated, .established) ∧
    (priority.expected .established other, inclusion.expected .negated via) =
      (.established, .negated) ∧
    priority.expected .negated .established = .established := by
  cases other <;> cases via <;> decide

@[legal_auxiliary "比较可缺省的非负计数与下界，缺数时保留未定"]
def reached (limit : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some n => if limit ≤ n then .established else .negated

/-- 已运到目的站。输入分别为实际运到用时和适用运到期限，按同一口径计日。 -/
@[legal_model] def lateArrival : LegalModel (Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_009", "2015-04-24"⟩ 16 "1"
       "铁路运输企业应当按照合同约定的期限或者国务院铁路主管部门规定的期限，将货物、包裹、行李运到目的站；逾期运到的，铁路运输企业应当支付违约金。"
     methods := [.literal]
     conclusion := "实际运到超过适用期限才触发本款违约金，等于期限时尚未逾期。"
     scopeNote := "不在合同与主管部门规定间自行选定期限，也不以运到推定交付。"
     externalFacts := ["同一票货物、包裹或行李的实际用时及适用期限。"] },
   fun actual limit => match actual, limit with
     | some d, some n => ofBool (decide (n < d))
     | _, _ => .undetermined⟩

theorem arrival_boundary (d n : Nat) (t : Option Nat) :
    (lateArrival.expected (some d) (some n) = .established ↔ n + 1 ≤ d) ∧
    lateArrival.expected t none = .undetermined ∧
    lateArrival.expected none t = .undetermined := by
  cases t <;> by_cases h : n < d <;> simp [lateArrival, ofBool, h] <;> omega

/-- 请求人须是本票的托运人、收货人或者旅客。非适格或未核者不裁断其权利。 -/
@[legal_model] def lossRequest :
    LegalModel (FactStatus → Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_009", "2015-04-24"⟩ 16 "2"
       "铁路运输企业逾期三十日仍未将货物、包裹、行李交付收货人或者旅客的，托运人、收货人或者旅客有权按货物、包裹、行李灭失向铁路运输企业要求赔偿。"
     methods := [.literal]
     conclusion := "逾期达到三十日且届时仍未交付，适格人可按灭失请求赔偿。"
     scopeNote := "货物、包裹、行李。只查请求事由，不推定实际灭失、最终赔偿或违约金。"
     externalFacts := ["请求人身份、依适用运到期限核定的逾期日数、所查时点是否仍未交付。"] },
   fun eligible days outstanding =>
     if eligible = .established then (reached 30 days).and outstanding else .undetermined⟩

theorem request_iff (e u : FactStatus) (n : Nat) :
    lossRequest.expected e (some n) u = .established ↔
      e = .established ∧ 29 < n ∧ u = .established := by
  cases e <;> by_cases h : 30 ≤ n <;>
    simp [lossRequest, reached, h, and_eq_established_iff, show 29 < n ↔ 30 ≤ n by omega]

theorem request_evidence (e u : FactStatus) (d : Option Nat) :
    (e ≠ .established → lossRequest.expected e d u = .undetermined) ∧
    lossRequest.expected .established none u =
      (if u = .negated then .negated else .undetermined) := by
  cases e <;> cases u <;> simp [lossRequest, reached, FactStatus.and]

/-- 经检查后依次查托运人承担检查费、企业承担检查费、企业赔偿检查损坏。
不符时本句没有解决损坏赔偿问题。 -/
@[legal_model] def inspection :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_009", "2015-04-24"⟩ 19 "1"
       "托运人应当如实填报托运单，铁路运输企业有权对填报的货物和包裹的品名、重量、数量进行检查。经检查，申报与实际不符的，检查费用由托运人承担；申报与实际相符的，检查费用由铁路运输企业承担，因检查对货物和包裹中的物品造成的损坏由铁路运输企业赔偿。"
     methods := [.literal]
     conclusion := "检查费用随申报是否相符而分流，相符且因检查致损时由企业赔偿。"
     scopeNote := "限企业已对填报的货物、包裹进行检查。未判断补交和加收。"
     externalFacts := ["品名、重量、数量核对后的相符结论，检查所致损坏。"] },
   fun accurate damage =>
     (accurate.not, accurate, if accurate = .established then damage else .undetermined)⟩

theorem inspection_split (d : FactStatus) :
    inspection.expected .established d = (.negated, .established, d) ∧
    inspection.expected .negated d = (.established, .negated, .undetermined) ∧
    inspection.expected .undetermined d = (.undetermined, .undetermined, .undetermined) := by
  exact ⟨rfl, rfl, rfl⟩

/-- 两项依次为依标准包装、无标准时妥善包装的义务。 -/
@[legal_model] def packing :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_009", "2015-04-24"⟩ 20 "1"
       "托运货物需要包装的，托运人应当按照国家包装标准或者行业包装标准包装；没有国家包装标准或者行业包装标准的，应当妥善包装，使货物在运输途中不因包装原因而受损坏。"
     methods := [.literal]
     conclusion := "需包装且两类标准均无才适用后段，一类标准存在即走前段。"
     scopeNote := "限托运货物，不处理标准之间的优先顺序。"
     externalFacts := ["需包装、存在适用的国家标准、存在适用的行业标准。"] },
   fun needed national industry =>
     let standard := national.or industry
     (needed.and standard, needed.and standard.not)⟩

theorem fallback_iff (p n i : FactStatus) :
    (packing.expected p n i).2 = .established ↔
      p = .established ∧ n = .negated ∧ i = .negated := by
  cases p <;> cases n <;> cases i <;> decide

example : packing.expected .established .negated .undetermined =
    (.undetermined, .undetermined) := by decide

/-- 已到站，由该票收货人或旅客领取。分别查欠费支付与逾期保管费。 -/
@[legal_model] def collection :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_009", "2015-04-24"⟩ 21 "1"
       "货物、包裹、行李到站后，收货人或者旅客应当按照国务院铁路主管部门规定的期限及时领取，并支付托运人未付或者少付的运费和其他费用；逾期领取的，收货人或者旅客应当按照规定交付保管费。"
     methods := [.literal]
     conclusion := "托运人未付或少付的部分应支付，保管费另看是否逾期领取。"
     scopeNote := "限货物、包裹、行李到站后的适格领取人。不以无人领取的处理期限推算免费期。"
     externalFacts := ["是否有未付项目、少付项目、按适用规定是否逾期领取。"] },
   fun unpaid short late => (unpaid.or short, late)⟩

theorem storage_without_arrears (a b l : FactStatus) :
    collection.expected a b l = (.negated, .established) ↔
      a = .negated ∧ b = .negated ∧ l = .established := by
  cases a <;> cases b <;> cases l <;> decide

/-! ## 第22条　先核处置限制，再逐阶段核对时间
第一段日数截至核查通知或公告义务的时点。已进入第二段时，第一段截至
实际启动通知或公告时。第二段只计随后实际接到通知或实际公告后的期间。
-/

/-- 须移交且禁止自行变卖。 -/
@[legal_model] def transfer : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_009", "2015-04-24"⟩ 22 "3"
       "对危险物品和规定限制运输的物品，应当移交公安机关或者有关部门处理，不得自行变卖。"
     methods := [.literal]
     conclusion := "危险或规定限制运输任一成立即须移交，企业不得自行变卖。"
     scopeNote := "不选择具体接收机关。"
     externalFacts := ["危险属性、规定限制运输的属性。"] },
   fun dangerous restricted => dangerous.or restricted⟩

/-- 一段等待期。已满通常期限无须再查缩短，未满时不能自定短期。 -/
@[legal_model] def waitPeriod :
    LegalModel (Nat → Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_009", "2015-04-24"⟩ 22 "4"
       "对不宜长期保存的物品，可以按照国务院铁路主管部门的规定缩短处理期限。"
     methods := [.literal]
     conclusion := "可能适用缩短处理期限时，仅凭未满通常期限不能排除处理条件。"
     scopeNote := "通常期限由前两款传入。仅核变卖前的程序，不缩短余款领回期。"
     externalFacts := ["本阶段依法计入的日数、不宜长期保存且本阶段可能依法缩短。"] },
   fun limit days short =>
     match reached limit days, short with
     | .established, _ => .established
     | .negated, .negated => .negated
     | _, _ => .undetermined⟩

/-- first 为第一阶段计入日数，unclaimed 为该阶段仍无人领取。
second 是实际接到通知或公告后的日数，未核或未提供时为 none。
未答复或公告后仍无人领取由 silent 表示。两段缩短可能性分别核定。
危险和限运属性只控制能否自行变卖。 -/
@[legal_model] structure Process where
  first : Option Nat
  unclaimed : FactStatus
  second : Option Nat
  silent : FactStatus
  shortFirst : FactStatus
  shortSecond : FactStatus
  dangerous : FactStatus
  restricted : FactStatus

/-- 企业自行变卖的程序判断。已知必须移交时，期限届满也不解除禁令。 -/
@[legal_model] def saleStep (p : Process) (start : FactStatus) (limit : Nat) : FactStatus :=
  (transfer.expected p.dangerous p.restricted).not.and
    (start.and ((waitPeriod.expected limit p.second p.shortSecond).and p.silent))

/-- 货物从发出领取货物通知起算。书面拒领另成通知事由。 -/
@[legal_model] def freight : LegalModel (Process → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_009", "2015-04-24"⟩ 22 "1"
       "自铁路运输企业发出领取货物通知之日起满三十日仍无人领取的货物，或者收货人书面通知铁路运输企业拒绝领取的货物，铁路运输企业应当通知托运人，托运人自接到通知之日起满三十日未作答复的，由铁路运输企业变卖；所得价款在扣除保管等费用后尚有余款的，应当退还托运人，无法退还、自变卖之日起一百八十日内托运人又未领回的，上缴国库。"
     methods := [.literal, .systematic]
     supporting := [⟨transfer.reading.source, .relatedProvision, "移交与禁售优先。"⟩,
                    ⟨waitPeriod.reading.source, .relatedProvision, "不宜久存的处理期限。"⟩]
     conclusion := "先查应通知托运人，再查托运人接到通知后满三十日未答复时由企业变卖的条件。"
     scopeNote := "第一项仅为本款通知事由，第二项包含第三款禁售限制。"
     externalFacts := ["发出领取通知后的日数和无人领取、收货人书面通知拒领、托运人接到通知后的日数及未答复。"] },
   fun p refused =>
     let start := refused.or ((waitPeriod.expected 30 p.first p.shortFirst).and p.unclaimed)
     -- 书面拒领与已领取的记录并存时，保留通知事由，但不能据此肯定可变卖。
     let basis := if p.unclaimed = .negated ∧ refused ≠ .negated then .undetermined else start
     (start, saleStep p basis 30)⟩

/-- 包裹从发出领取通知起算，行李从到站起算。 -/
@[legal_model, legal_non_action] inductive ArticleKind where
  | parcel | baggage
  deriving DecidableEq, Repr

@[legal_model] def kinds : LegalModel (List ArticleKind) :=
  ⟨{ source := .inEdition ⟨"cn_05_009", "2015-04-24"⟩ 22 "2"
       "自铁路运输企业发出领取通知之日起满九十日仍无人领取的包裹或者到站后满九十日仍无人领取的行李"
     methods := [.literal]
     conclusion := "公告程序在本款分别列出包裹与行李。"
     scopeNote := "只列本款公告对象，货物另循第一款。" },
   [.parcel, .baggage]⟩

@[legal_model] def kindsMapping : LegalModel.EnumerationMapping kinds :=
  { entries := [("自铁路运输企业发出领取通知之日起满九十日仍无人领取的包裹", [.parcel]),
                ("到站后满九十日仍无人领取的行李", [.baggage])] }

/-- first 为发出领取通知后的日数，arrival 为到站后的日数。 -/
@[legal_model] def announcement :
    LegalModel (ArticleKind → Process → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_009", "2015-04-24"⟩ 22 "2"
       "自铁路运输企业发出领取通知之日起满九十日仍无人领取的包裹或者到站后满九十日仍无人领取的行李，铁路运输企业应当公告，公告满九十日仍无人领取的，可以变卖；所得价款在扣除保管等费用后尚有余款的，托运人、收货人或者旅客可以自变卖之日起一百八十日内领回，逾期不领回的，上缴国库。"
     methods := [.literal, .systematic]
     supporting := [⟨transfer.reading.source, .relatedProvision, "移交与禁售优先。"⟩,
                    ⟨waitPeriod.reading.source, .relatedProvision, "不宜久存的处理期限。"⟩]
     conclusion := "分别从发出通知、到站计满九十日无人领取应公告，公告又满九十日仍无人领取才有通常变卖许可。"
     scopeNote := "第一项查本款公告事由，第二项查可自行变卖，不推定必须变卖。"
     externalFacts := ["发出通知、到站和公告各自的计入日数，两个阶段各自的无人领取事实。"] },
   fun kind p arrival =>
     let days := match kind with
       | .parcel => p.first
       | .baggage => arrival
     let start := (waitPeriod.expected 90 days p.shortFirst).and p.unclaimed
     (start, saleStep p start 90)⟩


@[legal_auxiliary "三值析取的肯定条件"]
private theorem orYes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 两段普通期限分别适用，第一段超出的部分不能补足第二段。 -/
theorem freight_iff (a b : Nat) (u s r : FactStatus) :
    (freight.expected ⟨some a, u, some b, s, .negated, .negated, .negated, .negated⟩ r).2 =
        .established ↔
      u ≠ .negated ∧ (r = .established ∨ (29 < a ∧ u = .established)) ∧ 29 < b ∧ s = .established := by
  cases u <;> cases r <;> by_cases ha : 30 ≤ a <;> by_cases hb : 30 ≤ b <;>
    simp [freight, saleStep, waitPeriod, reached, ha, hb, orYes,
      and_eq_established_iff, show 29 < a ↔ 30 ≤ a by omega, show 29 < b ↔ 30 ≤ b by omega,
      show (transfer.expected .negated .negated).not = .established by rfl]

theorem conflicting_collection (a b : Option Nat) :
    (freight.expected ⟨a, .negated, b, .established, .negated, .negated, .negated, .negated⟩
      .established).1 = .established ∧
    (freight.expected ⟨a, .negated, some 30, .established, .negated, .negated, .negated, .negated⟩
      .established).2 = .undetermined := by
  exact ⟨rfl, rfl⟩

theorem refusal_needs_receipt (p : Process) :
    (freight.expected {p with second := none} .established).1 = .established ∧
    (freight.expected {p with second := none} .established).2 ≠ .established := by
  simp [freight, saleStep, waitPeriod, reached, FactStatus.or, and_eq_established_iff]

theorem announcement_iff (k : ArticleKind) (n a b : Nat) (u s : FactStatus) :
    (announcement.expected k
      ⟨some n, u, some b, s, .negated, .negated, .negated, .negated⟩ (some a)).2 =
        .established ↔
      (match k with | .parcel => 89 < n | .baggage => 89 < a) ∧
      u = .established ∧ 89 < b ∧ s = .established := by
  cases k <;> by_cases hn : 90 ≤ n <;> by_cases ha : 90 ≤ a <;> by_cases hb : 90 ≤ b <;>
    simp [announcement, saleStep, waitPeriod, reached, hn, ha, hb, and_eq_established_iff,
      show 89 < n ↔ 90 ≤ n by omega, show 89 < a ↔ 90 ≤ a by omega,
      show 89 < b ↔ 90 ≤ b by omega,
      show (transfer.expected .negated .negated).not = .established by rfl]

theorem missing_period (p : Process) (k : ArticleKind) (a : Option Nat) :
    (announcement.expected k {p with second := none} a).2 ≠ .established ∧
    (announcement.expected .parcel {p with first := none} a).1 ≠ .established ∧
    (announcement.expected .baggage p none).1 ≠ .established ∧
    (freight.expected {p with first := none} .negated).1 ≠ .established := by
  simp [freight, announcement, saleStep, waitPeriod, reached, orYes, and_eq_established_iff]

theorem no_self_sale (p : Process) (r : FactStatus) (k : ArticleKind) (a : Option Nat)
    (h : p.dangerous = .established ∨ p.restricted = .established) :
    (freight.expected p r).2 = .negated ∧
    (announcement.expected k p a).2 = .negated := by
  have ht : transfer.expected p.dangerous p.restricted = .established := by
    rcases h with h | h
    · simp [transfer, h, FactStatus.or]
    · cases g : p.dangerous <;> simp [transfer, h, FactStatus.or]
  simp [freight, announcement, saleStep, ht, FactStatus.not, FactStatus.and]

theorem earlier_processing (limit n : Nat) (h : n < limit) (short : FactStatus)
    (hs : short ≠ .negated) :
    waitPeriod.expected limit (some n) short = .undetermined ∧
    waitPeriod.expected limit (some n) .negated = .negated := by
  cases short <;> simp_all [waitPeriod, reached, Nat.not_le.mpr h]

/-- 变卖后，按依法计入的日序判断是否已经超过领回期。
输入为扣费后净额（分）、变卖后日序、期内未领回、货物余款无法退还。
输出依次为货物、包裹或行李两种假设下的上缴条件。 -/
@[legal_model] def treasury :
    LegalModel (Int → Option Nat → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := freight.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨announcement.reading.source, .relatedProvision, "包裹、行李余款的另一路径。"⟩]
     conclusion := "两路均须有余款且超过一百八十日未领回，货物还须无法退还托运人。"
     scopeNote := "已变卖。第一款查托运人，第二款查托运人、收货人或者旅客。仅查上缴条件。"
     assumptions := ["第180日仍在期内，0表示起算时点。"]
     externalFacts := ["净额、变卖起算日序、相应权利人未领回、货物余款无法退还。"] },
   fun net day unclaimed impossible =>
     let expired := match day with
       | none => undetermined
       | some d => if 180 < d then established else negated
     let common := (ofBool (decide (0 < net))).and (expired.and unclaimed)
     (common.and impossible, common)⟩

theorem treasury_iff (m : Int) (n : Nat) (u i : FactStatus) :
    ((treasury.expected m (some n) u i).1 = .established ↔
      1 ≤ m ∧ 181 ≤ n ∧ u = .established ∧ i = .established) ∧
    ((treasury.expected m (some n) u i).2 = .established ↔
      1 ≤ m ∧ 181 ≤ n ∧ u = .established) := by
  by_cases hm : 0 < m <;> by_cases hn : 180 < n <;>
    simp [treasury, hm, hn, ofBool, and_eq_established_iff,
      show 1 ≤ m ↔ 0 < m by omega, show 181 ≤ n ↔ 180 < n by omega]

theorem treasury_missing (m : Int) (u i : FactStatus) :
    (treasury.expected m none u i).1 ≠ .established ∧
    (treasury.expected m none u i).2 ≠ .established := by
  simp [treasury, and_eq_established_iff]

example : treasury.expected 1 (some 181) .established .negated =
    (.negated, .established) := by decide

-- 同条多款分流，防止法源移到相邻条款而运算仍然通过。
example :
    [priority.reading.source, inclusion.reading.source, lateArrival.reading.source,
     lossRequest.reading.source, inspection.reading.source, packing.reading.source,
     collection.reading.source, freight.reading.source, announcement.reading.source,
     kinds.reading.source, transfer.reading.source,
     waitPeriod.reading.source].map (fun s => (s.provision.article, s.provision.paragraph)) =
      [(15, "2"), (15, "3"), (16, "1"), (16, "2"), (19, "1"), (20, "1"), (21, "1"), (22, "1"),
       (22, "2"), (22, "2"), (22, "3"), (22, "4")] := by decide

end CnLaw.Semantics.Economic.Railway.Delivery
