import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国航道法》涉航工程的通航保障
采用2016年7月2日修正并施行的文本。
https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202307/t20230724_3205765.html

第24至26条分别判断工程范围和履行情况，第27条合并范围，再看第31至33条。
每次查询同一工程，主体按条文固定。事实未核定用 undetermined。
否定仅针对所问条件，不据此推定准建、免责或处罚。工程技术评价由外部提供。
-/

namespace CnLaw.Semantics.Waterways.Protection
open CnLaw CnLaw.Organization

/-! ## 第24条与第26条第1款的空间条件 -/

/-- 建筑物、构筑物与航道的空间关系。 -/
@[legal_model, legal_non_action] inductive Crossing where
  | over | through
  deriving DecidableEq, Repr

@[legal_model] def crossings : LegalModel (List Crossing) :=
  ⟨{ source := .inEdition ⟨"cn_05_046", "2016-07-02"⟩ 24 "1"
        "跨越、穿越航道"
     methods := [.literal]
     conclusion := "两种关系任一即可，不要求兼具。"
     scopeNote := "仅列空间关系，建筑物种类另核。" },
   [.over, .through]⟩

@[legal_model] def crossingsTerms : LegalModel.EnumerationMapping crossings :=
  { entries := [("跨越", [.over]),
                ("穿越", [.through])] }

@[legal_model] def crossingTest : LegalModel (FactStatus → (Crossing → FactStatus) → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_046", "2016-07-02"⟩ 24 "1"
        "新建、改建、扩建（以下统称建设）跨越、穿越航道的桥梁、隧道、管道、缆线等建筑物、构筑物，应当符合该航道发展规划技术等级对通航净高、净宽、埋设深度等航道通航条件的要求。"
     methods := [.literal]
     conclusion := "先核建设对象和跨穿关系，再核规划技术等级要求。依次返回适用和不达标。"
     scopeNote := "建设含新建、改建、扩建。桥梁等例示不封闭，按适用的全部通航条件核定。"
     externalFacts := ["是否建设本条建筑物或构筑物、各空间关系、是否符合该规划等级要求。"] },
   fun works position meets =>
     let applies := works.and (FactStatus.all (crossings.expected.map fun i => (position i).not)).not
     (applies, applies.and meets.not)⟩

theorem crossing_failure (w m : FactStatus) (p : Crossing → FactStatus) :
    (crossingTest.expected w p m).2 = .established ↔
      (w = .established ∧ (p .over = .established ∨ p .through = .established)) ∧
        m = .negated := by
  simp only [crossingTest, crossings, List.map_cons, List.map_nil, FactStatus.all,
    FactStatus.and_eq_established_iff]
  cases p .over <;> cases p .through <;> cases m <;> simp +decide

/-- 临水位置，不代表已经落入航道保护范围。 -/
@[legal_model, legal_non_action] inductive Frontage where
  | river | lake | sea
  deriving DecidableEq, Repr

@[legal_model] def banks : LegalModel (List Frontage) :=
  ⟨{ source := .inEdition ⟨"cn_05_046", "2016-07-02"⟩ 26 "1"
        "临河、临湖、临海"
     methods := [.literal]
     conclusion := "任一位置符合即满足临水条件。"
     scopeNote := "保护范围另核。" },
   [.river, .lake, .sea]⟩

@[legal_model] def banksTerms : LegalModel.EnumerationMapping banks :=
  { entries := [("临河", [.river]),
                ("临湖", [.lake]),
                ("临海", [.sea])] }

@[legal_model] def bankTest : LegalModel (FactStatus → FactStatus → (Frontage → FactStatus) → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_046", "2016-07-02"⟩ 26 "1"
        "在航道保护范围内建设临河、临湖、临海建筑物或者构筑物，应当符合该航道通航条件的要求。"
     methods := [.literal]
     conclusion := "临水建设还须在保护范围内。依次返回适用和不符合通航条件。"
     scopeNote := "不据临水位置推定保护范围，不处理第二款的划定程序。"
     externalFacts := ["建设建筑物或构筑物、在保护范围内、各临水位置、是否符合该航道通航条件。"] },
   fun works inside position meets =>
     let near := (FactStatus.all (banks.expected.map fun i => (position i).not)).not
     let applies := (works.and inside).and near
     (applies, applies.and meets.not)⟩

theorem bank_failure (w i m : FactStatus) (p : Frontage → FactStatus) :
    (bankTest.expected w i p m).2 = .established ↔
      ((w = .established ∧ i = .established) ∧
        (p .river = .established ∨ p .lake = .established ∨ p .sea = .established)) ∧
      m = .negated := by
  simp only [bankTest, banks, List.map_cons, List.map_nil, FactStatus.all,
    FactStatus.and_eq_established_iff]
  cases p .river <;> cases p .lake <;> cases p .sea <;> cases m <;> simp +decide

/-! ## 第25条的闸坝建设与施工补救 -/

/-- 通航建筑物与主体工程比对的五个阶段，值表示时点类别。 -/
@[legal_model, legal_non_action] inductive Milestone where
  | planning | design | construction | acceptance | operation
  deriving DecidableEq, Repr

@[legal_model] def milestones : LegalModel (List Milestone) :=
  ⟨{ source := .inEdition ⟨"cn_05_046", "2016-07-02"⟩ 25 "1"
        "通航建筑物应当与主体工程同步规划、同步设计、同步建设、同步验收、同步投入使用。"
     methods := [.literal]
     conclusion := "五个阶段逐一核对，投入使用同步不能替代验收同步。"
     scopeNote := "只列比对阶段，不设日数容差。" },
   [.planning, .design, .construction, .acceptance, .operation]⟩

@[legal_model] def milestonesTerms : LegalModel.EnumerationMapping milestones :=
  { entries := [("同步规划", [.planning]),
                ("同步设计", [.design]),
                ("同步建设", [.construction]),
                ("同步验收", [.acceptance]),
                ("同步投入使用", [.operation])] }

@[legal_model] def damTest : LegalModel (FactStatus → FactStatus → FactStatus → (Milestone → FactStatus) → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_046", "2016-07-02"⟩ 25 "1"
        "在通航河流上建设永久性拦河闸坝，建设单位应当按照航道发展规划技术等级建设通航建筑物。"
     methods := [.literal, .systematic]
     supporting := [⟨milestones.reading.source, .relatedProvision, "同款第二句逐阶段核对。"⟩]
     conclusion := "通航河流上的永久性拦河闸坝须按规划等级建通航建筑物并满足全部同步要求。"
     scopeNote := "返回第一款工程范围及该款要求已适用且全部满足的状态。仅预留位置不能替代建设。"
     externalFacts := ["是否通航、是否建设永久性拦河闸坝、是否按等级建设、各阶段是否同步。"] },
   fun navigable permanent built sync =>
     let applies := navigable.and permanent
     (applies, (applies.and built).and (FactStatus.all (milestones.expected.map sync)))⟩

theorem dam_fulfilled (n p b : FactStatus) (s : Milestone → FactStatus) :
    (damTest.expected n p b s).2 = .established ↔
      ((n = .established ∧ p = .established) ∧ b = .established) ∧
      (s .planning = .established ∧ s .design = .established ∧
       s .construction = .established ∧ s .acceptance = .established ∧
       s .operation = .established) := by
  simp only [damTest, milestones, List.map_cons, List.map_nil, FactStatus.all,
    FactStatus.and_eq_established_iff, and_true]

theorem acceptance_unknown (a : FactStatus) :
    (damTest.expected .established .established .established
      (fun i => if i = .acceptance then a else .established)).2 = a := by
  cases a <;> decide

@[legal_model] def relief : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_046", "2016-07-02"⟩ 25 "2"
        "闸坝建设期间难以维持航道原有通航能力的，建设单位应当采取修建临时航道、安排翻坝转运等补救措施，所需费用由建设单位承担。"
     methods := [.literal]
     conclusion := "闸坝建设期间难以维持原有通航能力即触发建设单位补救及承担所需费用的义务，另查是否欠缺补救。"
     scopeNote := "临时航道、翻坝转运为例示，不限定手段，不推定对船方的金钱赔偿。"
     externalFacts := ["是否处在闸坝建设期间、维持原能力是否困难、是否采取相应补救措施。"] },
   fun during difficult remedied =>
     let duty := during.and difficult
     (duty, duty.and remedied.not)⟩

theorem relief_pending (d h r : FactStatus) :
    (relief.expected d h r).2 = .established ↔
      (d = .established ∧ h = .established) ∧ r = .negated := by
  cases d <;> cases h <;> cases r <;> decide

@[legal_model] def newPassage : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_046", "2016-07-02"⟩ 25 "3"
        "在不通航河流上建设闸坝后可以通航的，闸坝建设单位应当同步建设通航建筑物或者预留通航建筑物位置，通航建筑物建设费用除国家另有规定外，由交通运输主管部门承担。"
     methods := [.literal]
     conclusion := "原不通航而建闸坝后可以通航时，同步建设或预留位置满足其一即可。国家另有规定只影响默认费用分配。"
     scopeNote := "依次返回适用、适用且履行、交通运输主管部门承担建设费用的默认规则适用。未发生费用不推定应付款。"
     externalFacts := ["建坝前是否通航、建坝后可通航条件、同步建设、预留位置、国家另有规定。"] },
   fun navigable enabled built reserved overrideCost =>
     let applies := navigable.not.and enabled
     (applies, applies.and (built.or reserved), applies.and overrideCost.not)⟩

theorem passage_options (n e b r c : FactStatus) :
    ((newPassage.expected n e b r c).2.1 = .established ↔
      (n = .negated ∧ e = .established) ∧ (b = .established ∨ r = .established)) ∧
    ((newPassage.expected n e b r c).2.2 = .established ↔
      (n = .negated ∧ e = .established) ∧ c = .negated) := by
  cases n <;> cases e <;> cases b <;> cases r <;> cases c <;> decide

/-- 同一河流在建坝前的通航状态只能取一个值。两款不能同时肯定适用。 -/
theorem distinct_rivers (n p b e r c : FactStatus) (s : Milestone → FactStatus) :
    (damTest.expected n p b s).1 = .established →
    (newPassage.expected n e b r c).1 = .negated := by
  simp only [damTest, newPassage, FactStatus.and_eq_established_iff]
  rintro ⟨rfl, _⟩
  rfl

/-! ## 第27条的转引与特殊工程例外 -/

@[legal_model] def related : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_046", "2016-07-02"⟩ 27 "1"
        "建设本法第二十四条、第二十五条第一款、第二十六条第一款规定的工程（以下统称与航道有关的工程）"
     methods := [.literal, .systematic]
     supporting := [⟨crossingTest.reading.source, .relatedProvision, "跨穿工程。"⟩,
       ⟨damTest.reading.source, .relatedProvision, "仅第一款。"⟩,
       ⟨bankTest.reading.source, .relatedProvision, "保护范围内的临水工程。"⟩]
     conclusion := "取三类工程的并集，范围不因后半句的例外而缩小。"
     scopeNote := "输入依次取各工程测试的第一项，允许同一工程落入多类。"
     externalFacts := ["分别核定三处转引的工程归类。"] },
   fun crossing dam bank => crossing.or (dam.or bank)⟩

theorem related_iff (x d b : FactStatus) :
    (related.expected x d b = .established ↔
      x = .established ∨ d = .established ∨ b = .established) ∧
    (related.expected x d b = .negated ↔
      x = .negated ∧ d = .negated ∧ b = .negated) := by
  cases x <;> cases d <;> cases b <;> decide

@[legal_model] def lowering : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_046", "2016-07-02"⟩ 27 "1"
        "建设本法第二十四条、第二十五条第一款、第二十六条第一款规定的工程（以下统称与航道有关的工程），除依照法律、行政法规或者国务院规定进行的防洪、供水等特殊工程外，不得因工程建设降低航道通航条件。"
     methods := [.literal, .systematic]
     supporting := [⟨related.reading.source, .relatedProvision, "使用前半句的范围。"⟩]
     conclusion := "仅有防洪、供水等特殊性质还不够，须有法定依据并依其进行才适用例外。返回违反不得降低通航条件规定的状态。"
     scopeNote := "例外仅限本条禁令，不判断影响评价是否豁免。"
     externalFacts := ["涉航归类、特殊工程性质、是否依法律或行政法规或国务院规定进行、是否因建设降低通航条件。"] },
   fun project special lawful reduced =>
     (project.and reduced).and (special.and lawful).not⟩

theorem lowering_iff (p s l r : FactStatus) :
    lowering.expected p s l r = .established ↔
      (p = .established ∧ r = .established) ∧ (s = .negated ∨ l = .negated) := by
  cases p <;> cases s <;> cases l <;> cases r <;> decide

example : lowering.expected .established .established .undetermined .established =
    .undetermined := by decide

/-! ## 第31至33条。以下首参均为第27条的工程归类。 -/

@[legal_model] def adjustment : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
    FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_046", "2016-07-02"⟩ 31 "1"
        "与航道有关的工程施工影响航道正常功能的，负责航道管理的部门、海事管理机构应当根据需要对航标或者航道的位置、走向进行临时调整；影响消除后应当及时恢复。所需费用由建设单位承担，但因防洪抢险工程引起调整的除外。"
     methods := [.literal, .systematic]
     supporting := [⟨related.reading.source, .relatedProvision, "取第27条工程范围，未扣除特殊工程。"⟩]
     conclusion := "施工影响正常功能时，航道管理部门与海事管理机构按需调整。实际调整后，影响消除触发及时恢复。防洪抢险例外只排除建设单位的本条费用规则。"
     scopeNote := "依次核临时调整、及时恢复、建设单位承担所需费用。核实际调整后果不要求另证当初确有必要。影响与消除或调整记录矛盾、无调整却有抢险调整记录时，后两项未决。"
     externalFacts := ["工程范围、施工曾影响正常功能、当时调整必要性、是否为此实际调整、影响是否消除、调整是否因防洪抢险工程。"] },
   fun project impact needed adjusted ended emergency =>
     let affected := project.and impact
     let actual := affected.and adjusted
     let conflict := (impact.not.and (adjusted.or ended)).or (adjusted.not.and emergency)
     if conflict = .established then (affected.and needed, .undetermined, .undetermined)
     else (affected.and needed, actual.and ended, actual.and emergency.not)⟩

theorem adjustment_iff (p i n a e f : FactStatus) :
    ((adjustment.expected p i n a e f).1 = .established ↔
      (p = .established ∧ i = .established) ∧ n = .established) ∧
    ((adjustment.expected p i n a e f).2.1 = .established ↔
      ((p = .established ∧ i = .established) ∧ a = .established) ∧ e = .established) ∧
    ((adjustment.expected p i n a e f).2.2 = .established ↔
      ((p = .established ∧ i = .established) ∧ a = .established) ∧ f = .negated) := by
  simp only [adjustment]
  split
  · rename_i conflict
    simp only [FactStatus.and_eq_established_iff, reduceCtorEq, false_iff, true_and]
    constructor <;> rintro ⟨⟨⟨_, rfl⟩, rfl⟩, _⟩ <;> contradiction
  · simp only [FactStatus.and_eq_established_iff]
    cases f <;> simp +decide

theorem inconsistent_adjustment (p n e : FactStatus) :
    (adjustment.expected p .established n .negated e .established).2 =
      (.undetermined, .undetermined) := by
  cases e <;> rfl

theorem emergency_restore (n : FactStatus) :
    adjustment.expected .established .established n .established .established .established =
      (n, .established, .negated) := by
  cases n <;> decide

@[legal_model] def clearance : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_046", "2016-07-02"⟩ 32 "1"
        "与航道有关的工程竣工验收前，建设单位应当及时清除影响航道通航条件的临时设施及其残留物。"
     methods := [.literal, .systematic]
     supporting := [⟨related.reading.source, .relatedProvision, "取第27条工程范围，未扣除特殊工程。"⟩]
     conclusion := "对影响通航条件的临时设施及其残留物，分别核清除义务及建设单位是否已在竣工验收前及时完成。"
     scopeNote := "按对象逐件查询。验收时才清除不符合先后要求，不从未完成推定已经逾期。"
     externalFacts := ["工程范围、所查对象是否影响通航条件、清除是否在验收之前、是否及时。"] },
   fun project affects before timely =>
     let duty := project.and affects
     (duty, duty.and (before.and timely))⟩

theorem clearance_iff (p i b t : FactStatus) :
    (clearance.expected p i b t).2 = .established ↔
      (p = .established ∧ i = .established) ∧ (b = .established ∧ t = .established) := by
  simp only [clearance, FactStatus.and_eq_established_iff]

theorem not_before_acceptance (t : FactStatus) :
    clearance.expected .established .established .negated t =
      (.established, .negated) := by
  cases t <;> decide

@[legal_model] def danger : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_046", "2016-07-02"⟩ 33 "1"
        "与航道有关的工程建设活动不得危及航道安全。"
     methods := [.literal, .systematic]
     supporting := [⟨related.reading.source, .relatedProvision, "取第27条工程范围，未扣除特殊工程。"⟩]
     conclusion := "建设活动危及航道安全即触及禁止，不以已经损坏为要件。"
     scopeNote := "只判断是否触犯本款安全禁令。"
     externalFacts := ["工程范围及建设活动是否危及航道安全。"] },
   fun project risk => project.and risk⟩

@[legal_model] def redress : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_046", "2016-07-02"⟩ 33 "2"
        "与航道有关的工程建设活动损坏航道的，建设单位应当予以修复或者依法赔偿。"
     methods := [.literal, .systematic]
     supporting := [⟨related.reading.source, .relatedProvision, "取第27条工程范围，未扣除特殊工程。"⟩]
     conclusion := "建设活动损坏航道触发建设单位修复或依法赔偿义务，另核两条路径是否均未履行。"
     scopeNote := "损坏须有因果联系，不推断赔偿数额或谁有权选择。"
     externalFacts := ["工程范围、建设造成的航道损坏、是否完成修复、是否已依法赔偿。"] },
   fun project damage repaired paid =>
     let duty := project.and damage
     (duty, duty.and (repaired.or paid).not)⟩

theorem redress_pending (p d r c : FactStatus) :
    (redress.expected p d r c).2 = .established ↔
      (p = .established ∧ d = .established) ∧ (r = .negated ∧ c = .negated) := by
  cases p <;> cases d <;> cases r <;> cases c <;> decide

/-- 反例：特殊工程例外不改变涉航归类，也不解除安全禁令。 -/
theorem special_still_bound (d b : FactStatus) :
    let p := related.expected .established d b
    lowering.expected p .established .established .established = .negated ∧
    danger.expected p .established = .established ∧
    (redress.expected p .negated .undetermined .undetermined).1 = .negated := by
  cases d <;> cases b <;> decide

-- 独立核对转引顺序与款次，特别防止把第25条第3款列入第27条。
example :
    [crossings.reading.source,
     crossingTest.reading.source,
     milestones.reading.source,
     damTest.reading.source,
     relief.reading.source,
     newPassage.reading.source,
     banks.reading.source,
     bankTest.reading.source,
     related.reading.source,
     lowering.reading.source,
     adjustment.reading.source,
     clearance.reading.source,
     danger.reading.source,
     redress.reading.source].map (fun (source : LawSource.SourceText) =>
       (source.provision.article, source.provision.paragraph)) =
    [(24, "1"), (24, "1"), (25, "1"), (25, "1"), (25, "2"), (25, "3"),
     (26, "1"), (26, "1"), (27, "1"), (27, "1"), (31, "1"), (32, "1"), (33, "1"), (33, "2")] := by
  decide

end CnLaw.Semantics.Waterways.Protection
