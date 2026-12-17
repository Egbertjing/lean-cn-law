import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.VotingThreshold

/-!
# 《中华人民共和国全国人民代表大会和地方各级人民代表大会选举法》
2020-10-17 第七次修正，2020-10-18 施行。
https://wb.flk.npc.gov.cn/flfg/PDF/806564dfba8d4e23bf132d25a01035fe.pdf

第 28–32 条从名单救济到候选人筛选，第 44、45 条核首次直接选举的末席同票，
第 50、53 条区分提出罢免和通过罢免。各项仅核所列条件，不确认选举效力。
人数和日距均为经核实的计数，资格、程序归属和记录真实性由外部核定。
-/
namespace CnLaw.Semantics.Constitutional.Election.Procedure
open CnLaw CnLaw.Organization CnLaw.VotingThreshold

/-- 距选举日的有符号天数，提前为正。恰在界日时，按输入的界日口径判断。 -/
@[legal_model] def publication : LegalModel (FactStatus → Int → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_002", "2020-10-17"⟩ 28 "1"
       "选民名单应在选举日的二十日以前公布"
     methods := [.literal]
     conclusion := "比较公布日至选举日的日距。恰好提前二十日时区分计入与不计入界日。"
     scopeNote := "只核公布时点，不核发证。"
     assumptions := ["以前是否含界日作为参数，未核定时只在界日返回未决。"] },
   fun inclusive lead =>
     if lead < 20 then .negated else if 20 < lead then .established else inclusive⟩

theorem publication_boundary (i : FactStatus) (d : Int) :
    (publication.expected i d = .established ↔ 21 ≤ d ∨ (d = 20 ∧ i = .established)) ∧
    (publication.expected i d = .undetermined ↔ d = 20 ∧ i = .undetermined) := by
  simp [publication]
  grind

/-- 同一异议案依次输入公布至申诉、申诉至决定、决定至起诉的自然日差。
    返回三个独立结果，决定逾期不自动剥夺诉权。 -/
@[legal_model] def reviewTimes :
    LegalModel (FactStatus → Bool → Int → Nat → Nat → Nat → FactStatus →
      Bool × Bool × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_002", "2020-10-17"⟩ 29 "1"
       "对于公布的选民名单有不同意见的，可以在选民名单公布之日起五日内向选举委员会提出申诉。选举委员会对申诉意见，应在三日内作出处理决定。申诉人如果对处理决定不服，可以在选举日的五日以前向人民法院起诉"
     methods := [.literal]
     conclusion := "申诉和处理分别从公布和提出申诉计时。对决定不服者的起诉界日倒推自选举日。"
     scopeNote := "只核已发生且先后顺序已确认的四个事件，不核判决、送达或顺延。"
     assumptions := ["起日计作第一日则日差加一，否则以日差计。两个期间同用该参数。五日以前的界日另核。"]
     externalFacts := ["公布提前天数、各段日差及申诉人是否不服。"] },
   fun inclusive countStart lead complaint handling waitDays dissatisfied =>
     let offset := if countStart then 1 else 0
     let left := lead - complaint - handling - waitDays
     (decide (complaint + offset ≤ 5), decide (handling + offset ≤ 3),
       dissatisfied.and (if left < 5 then .negated else if 5 < left then .established else inclusive))⟩

/-- 两种起日算法下的最后一日及次日，其他事件不改变各自的期间。 -/
theorem complaint_decision_limits (i start lead a b w f) :
    let result := reviewTimes.expected i start lead a b w f
    (result.1 = true ↔ a ≤ (if start then 4 else 5)) ∧
    (result.2.1 = true ↔ b ≤ (if start then 2 else 3)) := by
  cases start <;> simp [reviewTimes] <;> omega

theorem suit_boundary (i : FactStatus) (start : Bool) (a b w : Nat) (d : Int) :
    (reviewTimes.expected i start (d + a + b + w) a b w .established).2.2 =
      (if d < 5 then .negated else if 5 < d then .established else i) := by
  have h : d + a + b + w - a - b - w = d := by omega
  simp only [reviewTimes, h]
  exact FactStatus.established_and _

/-- 同一日程只改变起日算法或界日算法，分别改变申诉、处理和起诉判断。 -/
theorem counting_difference (w : Nat) :
    reviewTimes.expected .established false (13 + (w : Int)) 5 3 w .established =
      (true, true, .established) ∧
    reviewTimes.expected .negated true (13 + (w : Int)) 5 3 w .established =
      (false, false, .negated) := by
  have h : 13 + (w : Int) - 5 - 3 - w = 5 := by omega
  simp [reviewTimes, h, FactStatus.established_and]

/-- 第 30 条第 2 款的两组推荐主体，身份限于相应选区或选举单位。 -/
@[legal_model, legal_non_action] inductive Proposer where
  | party | peopleGroup | voter | deputy
  deriving DecidableEq, Repr

@[legal_model] def proposers : LegalModel (List Proposer) :=
  ⟨{ source := .inEdition ⟨"cn_02_002", "2020-10-17"⟩ 30 "2"
       "各政党、各人民团体，可以联合或者单独推荐代表候选人。选民或者代表，十人以上联名，也可以推荐代表候选人。"
     methods := [.literal]
     conclusion := "政党、人民团体可以联合或单独推荐，选民、代表各循联名途径。"
     scopeNote := "仅列推荐主体，不把接受推荐者列入。" },
   [.party, .peopleGroup, .voter, .deputy]⟩

@[legal_model] def proposerTerms : LegalModel.EnumerationMapping proposers where
  entries := [("各政党", [.party]), ("各人民团体", [.peopleGroup]),
              ("选民或者代表", [.voter, .deputy])]

/-- 组织单独或联合推荐不查个人联名数。个人路径输入每组有效联名数中的最小值，
    从而核对该人参加的每组联名。人数未核定用 none。 -/
@[legal_model] def nomination : LegalModel (Option Proposer → Option Nat → Nat → Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_002", "2020-10-17"⟩ 30 "3"
       "各政党、各人民团体联合或者单独推荐的代表候选人的人数，每一选民或者代表参加联名推荐的代表候选人的人数，均不得超过本选区或者选举单位应选代表的名额。"
     methods := [.literal, .systematic]
     supporting := [⟨proposers.reading.source, .relatedProvision, "区分组织推荐和十人以上联名。"⟩]
     conclusion := "按组织推荐或每人的累计推荐人数核上限。十人以上含十人，不得超过允许等额。"
     scopeNote := "只核实际推荐，不核汇总名单；零名额、无推荐或主体未核定时未决。"
     externalFacts := ["推荐身份、各组联名人数的最小值、应选人数、该主体推荐的不同人选总数。"] },
   fun who signatures seats names =>
     if seats = 0 ∨ names = 0 then .undetermined
     else match who with
       | none => .undetermined
       | some .party | some .peopleGroup => .ofBool (decide (names ≤ seats))
       | some .voter | some .deputy =>
         (FactStatus.ofBool (decide (names ≤ seats))).and
           (match signatures with
            | none => .undetermined
            | some n => .ofBool (decide (10 ≤ n)))⟩

theorem nomination_iff (who sigs s c) :
    nomination.expected who sigs s c = .established ↔
      0 < c ∧ c ≤ s ∧ (who = some .party ∨ who = some .peopleGroup ∨
        ((who = some .voter ∨ who = some .deputy) ∧ ∃ n, sigs = some n ∧ 9 < n)) := by
  cases who with
  | none => simp [nomination]
  | some p => cases p <;> cases sigs <;> simp [nomination, FactStatus.ofBool] <;>
      grind [FactStatus.and_eq_established_iff]

theorem nomination_unknown (who sigs s c) :
    nomination.expected who sigs s c = .undetermined ↔
      s = 0 ∨ c = 0 ∨ who = none ∨
        ((who = some .voter ∨ who = some .deputy) ∧ sigs = none ∧ c ≤ s) := by
  have neg (x : FactStatus) : FactStatus.negated.and x = .negated := rfl
  rcases who with _ | p
  · simp [nomination]
  cases p <;> cases sigs <;> by_cases h : c ≤ s <;> simp [nomination, h, FactStatus.ofBool, FactStatus.established_and, neg] <;> grind

/-- 正常换届的差额以应选名额为分母。先直接选举，后间接选举。 -/
@[legal_model] def bands : LegalModel (ExcessRatioBand × ExcessRatioBand) :=
  ⟨{ source := .inEdition ⟨"cn_02_002", "2020-10-17"⟩ 31 "2"
       "由选民直接选举人民代表大会代表的，代表候选人的人数应多于应选代表名额三分之一至一倍；由县级以上的地方各级人民代表大会选举上一级人民代表大会代表的，代表候选人的人数应多于应选代表名额五分之一至二分之一。"
     methods := [.literal]
     conclusion := "多于是候选人数多于名额，至连接的差额比例两端均计入。"
     scopeNote := "不含另行选举只选一人及任期内补选。" },
   (⟨1, 3, 1, 1⟩, ⟨1, 5, 1, 2⟩)⟩

/-- 同一候选人数分别按两种选举方式核验，零席不构成差额选举。 -/
@[legal_model] def slate : LegalModel (Nat → Nat → Bool × Bool) :=
  ⟨{ source := .inEdition ⟨"cn_02_002", "2020-10-17"⟩ 31 "1"
       "全国和地方各级人民代表大会代表实行差额选举，代表候选人的人数应多于应选代表的名额。"
     methods := [.systematic]
     supporting := [⟨bands.reading.source, .relatedProvision, "分别适用两种比例。"⟩]
     conclusion := "人数须严格超过名额，超出部分按比例下限向上取整、上限向下取整。"
     scopeNote := "仅检验人数，不判断提名来源。" },
   fun s c =>
     let fits := fun (b : ExcessRatioBand) =>
       decide (s < c ∧ b.minExcess s ≤ c - s ∧ c - s ≤ b.maxExcess s)
     (fits bands.expected.1, fits bands.expected.2)⟩

theorem slate_bounds (s c : Nat) :
    ((slate.expected s c).1 = true ↔ 0 < s ∧ 4*s ≤ 3*c ∧ c ≤ 2*s) ∧
    ((slate.expected s c).2 = true ↔ 0 < s ∧ 6*s ≤ 5*c ∧ 2*c ≤ 3*s) := by
  simp [slate, bands, ExcessRatioBand.minExcess, ExcessRatioBand.maxExcess]
  omega

/-- 任何单个推荐主体合规推荐的全部人选，单独拿来都不够组成差额名单。 -/
theorem one_proposer_insufficient (p n s c)
    (h : nomination.expected p n s c = .established) :
    slate.expected s c = (false, false) := by
  rw [nomination_iff] at h
  rw [Prod.ext_iff]
  simp [slate, Nat.not_lt.mpr h.2.1]

/-- 间接选举。分别返回时间达标与按人数是否须预选，未达最低差额时不指定下一步。 -/
@[legal_model] def preliminary : LegalModel (Nat → Nat → Nat → Bool × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_002", "2020-10-17"⟩ 32 "2"
       "县级以上的地方各级人民代表大会在选举上一级人民代表大会代表时，提名、酝酿代表候选人的时间不得少于两天。各该级人民代表大会主席团将依法提出的代表候选人名单及代表候选人的基本情况印发全体代表，由全体代表酝酿、讨论。如果所提代表候选人的人数符合本法第三十一条规定的差额比例，直接进行投票选举。如果所提代表候选人的人数超过本法第三十一条规定的最高差额比例，进行预选，根据预选时得票多少的顺序，按照本级人民代表大会的选举办法根据本法确定的具体差额比例，确定正式代表候选人名单，进行投票选举。"
     methods := [.literal, .systematic]
     supporting := [⟨bands.reading.source, .relatedProvision, "引用间接选举的上下限。"⟩]
     conclusion := "提名、酝酿合计至少两天。符合比例直接投票，超上限须预选，低于下限未决。"
     scopeNote := "只核该两项，不从时间不足推定预选义务消失，不生成预选后名单。"
     externalFacts := ["应选人数、依法提出的人选总数和提名酝酿天数。"] },
   fun s c days =>
     (decide (2 ≤ days), if s = 0 then .undetermined
       else if (slate.expected s c).2 then .negated
       else if bands.expected.2.maxExcess s < c - s then .established else .undetermined)⟩

theorem preliminary_route (s c days : Nat) :
    let result := preliminary.expected s c days
    (result.1 = true ↔ 1 < days) ∧
    (result.2 = .established ↔ 0 < s ∧ 3*s < 2*c) ∧
    (result.2 = .negated ↔ 0 < s ∧ 6*s ≤ 5*c ∧ 2*c ≤ 3*s) ∧
    (result.2 = .undetermined ↔ s = 0 ∨ 5*c < 6*s) := by
  simp [preliminary, (slate_bounds s c).2, bands, ExcessRatioBand.maxExcess]
  grind

/-- 即使预选前人数已超上限且时间合规，一席时也不能从原名单筛出合比例的名单。 -/
theorem preliminary_cannot_reduce (c days : Nat) (hc : 2 ≤ c) (hd : 2 ≤ days) :
    preliminary.expected 1 c days = (true, .established) ∧
    ∀ k ≤ c, (slate.expected 1 k).2 = false := by
  rw [Prod.ext_iff]
  refine ⟨⟨(preliminary_route ..).1.mpr (by omega),
    (preliminary_route ..).2.1.mpr (by omega)⟩, ?_⟩
  intro k _
  rw [← Bool.not_eq_true, (slate_bounds ..).2]
  omega

/-- 每张有效票至多选应选人数，投票总张数不超过人数。据此核排名的最低用票量。
    同票组含本人，更高者每人至少多一票，且无人能超过参加人数。 -/
@[legal_model] def capacity : LegalModel (Nat → Nat → Nat → Nat → Nat → Bool) :=
  ⟨{ source := .inEdition ⟨"cn_02_002", "2020-10-17"⟩ 44 "2"
       "每一选票所选的人数，多于规定应选代表人数的作废，等于或者少于规定应选代表人数的有效。"
     methods := [.systematic]
     supporting := [⟨.inEdition ⟨"cn_02_002", "2020-10-17"⟩ 44 "1"
       "每次选举所投的票数，多于投票人数的无效，等于或者少于投票人数的有效。",
       .relatedProvision, "有效选举中投票张数以投票人数为上界。"⟩]
     conclusion := "有效票所选总人次至多为参加人数乘应选名额，已知排名给出所需总人次下界。"
     scopeNote := "只排除数值不可能的排名，不核原始票面及其他人选。" },
   fun seats voters votes higher peers =>
     decide ((higher + peers + 1) * votes + higher ≤ seats * voters ∧
       votes ≤ voters ∧ (higher = 0 ∨ votes < voters))⟩

/-- 每三名投票者各选两人，甲乙、乙丙、丙甲各一张，三人并列恰用尽容量。
    若声称其中一人还多得至少一票，该排名已不可能。 -/
theorem two_seat_capacity (k : Nat) (hk : 0 < k) :
    capacity.expected 2 (3*k) (2*k) 0 2 = true ∧
    capacity.expected 2 (3*k) (2*k) 1 1 = false := by
  simp [capacity]
  omega

/-- 即使三席尚有余量，已获全票者也不可能还有得票更高者。 -/
theorem unanimous_rank (p : Nat) (hp : 0 < p) :
    capacity.expected 3 p p 0 1 = true ∧ capacity.expected 3 p p 1 0 = false := by
  simp [capacity]
  omega

/-- 全体选民、参加投票者、该候选人得票数。仅核首次直接选举的两道过半线。 -/
@[legal_model] def majorities : LegalModel (Nat → Nat → Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_002", "2020-10-17"⟩ 45 "1"
       "在选民直接选举人民代表大会代表时，选区全体选民的过半数参加投票，选举有效。代表候选人获得参加投票的选民过半数的选票时，始得当选。"
     methods := [.literal]
     conclusion := "先按全体核参加人数，再按参加人数核个人得票。过半严格排除恰半。"
     scopeNote := "核对多席末位同票的必要前提。人数矛盾或空选区未决，不代替票数有效性审查。" },
   fun total voters votes =>
     if total = 0 ∨ total < voters ∨ voters < votes then .undetermined
     else .ofBool (strictHalf.meets voters total && strictHalf.meets votes voters)⟩

/-- 高于该候选人者、与其同票的其他人，按同一份已核实的排名统计。 -/
@[legal_model] def revote :
    LegalModel (FactStatus → Nat → Nat → Nat → Nat → Nat → Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_002", "2020-10-17"⟩ 45 "3"
       "获得过半数选票的代表候选人的人数超过应选代表名额时，以得票多的当选。如遇票数相等不能确定当选人时，应当就票数相等的候选人再次投票，以得票多的当选。"
     methods := [.systematic]
     supporting := [⟨majorities.reading.source, .relatedProvision, "先核直接选举的两道过半线。"⟩,
                    ⟨capacity.reading.source, .relatedProvision, "排除超出有效票容量的排名。"⟩]
     conclusion := "得票更高者未占满席位，而连同同票组又超额时，才因该组同票无法定人。"
     scopeNote := "仅核首次直接选举中该人是否须因同票再次投票，不处理不足名额另行选举。"
     externalFacts := ["主体、选票有效性、席数和排名可实现性须已核实，缺证或矛盾传未决。"] },
   fun verified seats total voters votes higher peers =>
     if verified ≠ .established ∨ seats = 0 ∨
         capacity.expected seats voters votes higher peers = false then .undetermined
     else match majorities.expected total voters votes with
       | .established => .ofBool (decide (higher < seats ∧ seats ≤ higher + peers))
       | other => other⟩

theorem revote_iff (v s n p a h t) :
    revote.expected v s n p a h t = .established ↔
      v = .established ∧ capacity.expected s p a h t = true ∧ p ≤ n ∧ a ≤ p ∧ n < 2*p ∧ p < 2*a ∧ h < s ∧ s < h+t+1 := by
  simp [revote, majorities, strictHalf, RatioThreshold.meets, FactStatus.ofBool]
  grind

theorem revote_unknown (v s n p a h t) :
    revote.expected v s n p a h t = .undetermined ↔
      v ≠ .established ∨ s = 0 ∨ capacity.expected s p a h t = false ∨ n = 0 ∨ n < p ∨ p < a := by
  simp [revote, majorities, strictHalf, RatioThreshold.meets, FactStatus.ofBool]
  grind

-- 两席，三人各得两票（每张选两人，三种组合各一次）。
example : revote.expected .established 2 5 3 2 0 2 = .established := by decide
example : revote.expected .established 2 5 3 2 0 1 = .negated := by decide
example : revote.expected .established 2 6 3 2 0 2 = .negated := by decide

/-- 第 50 条的被罢免代表所属层级。 -/
@[legal_model, legal_non_action] inductive Level where
  | county | township
  deriving DecidableEq, Repr

@[legal_model] def thresholds : LegalModel (List (Level × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_02_002", "2020-10-17"⟩ 50 "1"
       "对于县级的人民代表大会代表，原选区选民五十人以上联名，对于乡级的人民代表大会代表，原选区选民三十人以上联名"
     methods := [.literal]
     conclusion := "原选区选民联名人数按被罢免代表层级分别取下限，以上含本数。"
     scopeNote := "仅县、乡两级，间接选出的代表另核。" },
   [(.county, 50), (.township, 30)]⟩

@[legal_model] def levelTerms : LegalModel.EnumerationMapping thresholds where
  entries := [("对于县级的人民代表大会代表，原选区选民五十人以上联名", [(.county, 50)]),
              ("对于乡级的人民代表大会代表，原选区选民三十人以上联名", [(.township, 30)])]

/-- 在已向县级人大常委会提出的场景，核有效联名人数、书面形式和写明理由。 -/
@[legal_model] def request :
    LegalModel (Option Level → Nat → Nat → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_002", "2020-10-17"⟩ 50 "1"
       "对于县级的人民代表大会代表，原选区选民五十人以上联名，对于乡级的人民代表大会代表，原选区选民三十人以上联名，可以向县级的人民代表大会常务委员会书面提出罢免要求。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_02_002", "2020-10-17"⟩ 50 "2"
       "罢免要求应当写明罢免理由。",
       .relatedProvision, "书面要求须写明理由。"⟩]
     conclusion := "联名达标还须书面提出并说明理由。联名人数超过原选区选民数则记录待核。"
     scopeNote := "只核提出要求，不核申辩和表决。主体或层级不明用 none。"
     externalFacts := ["原选区选民数、有效联名数、书面形式、是否写明理由。"] },
   fun level total signed written reasons =>
     if total = 0 ∨ total < signed ∨ (written = .negated ∧ reasons = .established) then .undetermined
     else match level.bind (fun l => thresholds.expected.lookup l) with
       | none => .undetermined
       | some minimum => (FactStatus.ofBool (decide (minimum ≤ signed))).and (written.and reasons)⟩

theorem request_iff (l n k w r) :
    request.expected l n k w r = .established ↔
      k ≤ n ∧ w = .established ∧ r = .established ∧
        ((l = some .county ∧ 49 < k) ∨ (l = some .township ∧ 29 < k)) := by
  cases l with
  | none => simp [request]
  | some level => cases level <;> simp [request, thresholds, List.lookup, FactStatus.ofBool] <;>
      grind [FactStatus.and_eq_established_iff]

theorem request_missing (n k w r) :
    request.expected none n k w r = .undetermined ∧
    (∀ l, n = 0 ∨ n < k ∨ (w = .negated ∧ r = .established) → request.expected l n k w r = .undetermined) := by
  simp [request]
  grind

/-- 县乡罢免表决以原选区全体选民为分母。 -/
@[legal_model] def recallVote : LegalModel (Nat → Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_002", "2020-10-17"⟩ 53 "1"
       "罢免县级和乡级的人民代表大会代表，须经原选区过半数的选民通过。"
     methods := [.literal]
     conclusion := "通过人数须严格超过原选区选民总数的一半。"
     scopeNote := "只核县乡表决票数，不用提出要求时的联名数代替赞成票。" },
   fun n yes => if n = 0 ∨ n < yes then .undetermined else .ofBool (strictHalf.meets yes n)⟩

theorem recall_boundary (n y : Nat) :
    (recallVote.expected n y = .established ↔ y ≤ n ∧ n < 2*y) ∧
    (recallVote.expected n y = .undetermined ↔ n = 0 ∨ n < y) := by
  simp [recallVote, strictHalf, RatioThreshold.meets, FactStatus.ofBool]
  grind

/-- 同样的人数用作两次独立核验。达到两级联名下限仍可能恰好只占半数。 -/
theorem signatures_not_majority (k : Nat) (hk : 50 ≤ k) (l : Level) :
    request.expected (some l) (2*k) k .established .established = .established ∧
    recallVote.expected (2*k) k = .negated ∧
    recallVote.expected (2*k) (k+1) = .established := by
  rw [request_iff, (recall_boundary ..).1]
  cases l <;> simp [recallVote, strictHalf, RatioThreshold.meets, FactStatus.ofBool] <;> grind

-- 同法连续条款及同条不同款容易错挂。独立固定条款序列，含投票张数及写明理由的辅助依据。
example :
    ([publication.reading.source, reviewTimes.reading.source, proposers.reading.source,
      nomination.reading.source, bands.reading.source, slate.reading.source,
      preliminary.reading.source, capacity.reading.source, majorities.reading.source, revote.reading.source,
      thresholds.reading.source, request.reading.source, recallVote.reading.source] ++
      (capacity.reading.supporting ++ request.reading.supporting).map (·.source)).map
        (fun src => (src.provision.article, src.provision.paragraph)) =
    [(28, "1"), (29, "1"), (30, "2"), (30, "3"), (31, "2"), (31, "1"), (32, "2"),
     (44, "2"), (45, "1"), (45, "3"), (50, "1"), (50, "1"), (53, "1"), (44, "1"), (50, "2")] := by decide

end CnLaw.Semantics.Constitutional.Election.Procedure
