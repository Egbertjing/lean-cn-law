import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Social.Charity.Fundraising

/-!
# 《中华人民共和国慈善法》组织治理与慈善信托备案
2023-12-29 修正，2024-09-05 施行。第9、10、14、16、18、45、48、73条。
https://mzt.fj.gov.cn/mgj/flfg/202409/t20240906_6513071.htm

依次核对登记条件与期限、交易回避、禁任期间、清算财产去向及三类备案。
每次核同一案件。日数是外部依法核定的计入日数，未核定用 none。
-/
namespace CnLaw.Semantics.Charity.Governance
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive Requirement where
  | purpose | nonprofit | nameAndAddress | charter | assets | bodiesAndLeaders | otherRequirements
  deriving DecidableEq, Repr

@[legal_model] def requirements : LegalModel (List Requirement) :=
  ⟨{ source := ⟨.fromFamily CharityFundraising.family .v2023 9 "1",
        "慈善组织应当符合下列条件："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨.fromFamily CharityFundraising.family .v2023 9 "1.1",
        "（一）以开展慈善活动为宗旨；"⟩, .relatedProvision, "第1项条件。"⟩,
       ⟨⟨.fromFamily CharityFundraising.family .v2023 9 "1.2",
        "（二）不以营利为目的；"⟩, .relatedProvision, "第2项条件。"⟩,
       ⟨⟨.fromFamily CharityFundraising.family .v2023 9 "1.3",
        "（三）有自己的名称和住所；"⟩, .relatedProvision, "第3项条件。"⟩,
       ⟨⟨.fromFamily CharityFundraising.family .v2023 9 "1.4",
        "（四）有组织章程；"⟩, .relatedProvision, "第4项条件。"⟩,
       ⟨⟨.fromFamily CharityFundraising.family .v2023 9 "1.5",
        "（五）有必要的财产；"⟩, .relatedProvision, "第5项条件。"⟩,
       ⟨⟨.fromFamily CharityFundraising.family .v2023 9 "1.6",
        "（六）有符合条件的组织机构和负责人；"⟩, .relatedProvision, "第6项条件。"⟩,
       ⟨⟨.fromFamily CharityFundraising.family .v2023 9 "1.7",
        "（七）法律、行政法规规定的其他条件。"⟩, .relatedProvision, "第7项条件。"⟩]
     conclusion := "七项累积适用，第七项保留其他法律、行政法规的要求。"
     scopeNote := "复合项中各条件均须具备。" },
   [.purpose, .nonprofit, .nameAndAddress, .charter, .assets, .bodiesAndLeaders, .otherRequirements]⟩

@[legal_model] def requirementTerms : LegalModel.EnumerationMapping requirements where
  entries := [
    ("以开展慈善活动为宗旨", [.purpose]),
    ("不以营利为目的", [.nonprofit]),
    ("有自己的名称和住所", [.nameAndAddress]),
    ("有组织章程", [.charter]),
    ("有必要的财产", [.assets]),
    ("有符合条件的组织机构和负责人", [.bodiesAndLeaders]),
    ("法律、行政法规规定的其他条件", [.otherRequirements])]

/-- 对已受理的新设申请，依次输出应准予并公告、应拒绝并书面说明理由。 -/
@[legal_model] def decision : LegalModel ((Requirement → FactStatus) → FactStatus × FactStatus) :=
  ⟨{ source := ⟨.fromFamily CharityFundraising.family .v2023 10 "1",
        "设立慈善组织，应当向县级以上人民政府民政部门申请登记，民政部门应当自受理申请之日起三十日内作出决定。符合本法规定条件的，准予登记并向社会公告；不符合本法规定条件的，不予登记并书面说明理由。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨requirements.reading.source, .relatedProvision, "依第九条逐项核实。"⟩]
     conclusion := "全部具备才应准予并公告。有一项确定不符即应拒绝并书面说明理由。"
     scopeNote := "限向县级以上人民政府民政部门提出且已受理的新设登记。"
     externalFacts := ["逐项核定，包括其他适用条件是否全部满足。"] },
   fun evidence =>
     let ok := FactStatus.all (requirements.expected.map evidence)
     (ok, ok.not)⟩

theorem grant_iff (e : Requirement → FactStatus) :
    (decision.expected e).1 = .established ↔ ∀ r, e r = .established := by
  change FactStatus.all (requirements.expected.map e) = _ ↔ _
  rw [FactStatus.all_eq_established_iff]
  constructor
  · intro h r
    apply h
    exact List.mem_map.mpr ⟨r, by cases r <;> decide, rfl⟩
  · intro h x hx
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
    exact h r

theorem residual_condition (s : FactStatus) :
    decision.expected (fun r => if r = .otherRequirements then s else .established) =
      (s, s.not) := by cases s <;> decide

/-- 核对受理后的决定时间。延长日数是实际采用的增量，零表示未延长。
特殊需要、国务院民政部门批准及延长适当性分开取证。 -/
@[legal_model] structure Extension where
  need : FactStatus
  approval : FactStatus
  appropriate : FactStatus
  extra : Option Nat

@[legal_model] def registrationTime : LegalModel (Extension → Option Nat → FactStatus) :=
  ⟨{ source := ⟨.fromFamily CharityFundraising.family .v2023 10 "3",
        "有特殊情况需要延长登记或者认定期限的，报经国务院民政部门批准，可以适当延长，但延长的期限不得超过六十日。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨decision.reading.source, .relatedProvision, "新设登记自受理起三十日。"⟩]
     conclusion := "原期内无须借助延长。超出原期须有适当且获批的特殊延长，增量至多六十日。"
     scopeNote := "只核登记决定能否由该期限支持，不判断决定效力或认定程序。"
     externalFacts := ["受理至决定的计入日数、特殊需要、批准、适当性及延长日数。"] },
   fun e days => match days with
   | none => .undetermined
   | some d =>
     if d ≤ 30 then .established
     else if d > 90 then .negated
     else (e.need.and (e.approval.and e.appropriate)).and
       (match e.extra with
        | none => .undetermined
        | some n => .ofBool (decide (n ≤ 60 ∧ d ≤ 30 + n)))⟩

theorem ordinary_days (e : Extension) (d : Nat) (h : d ≤ 30) :
    registrationTime.expected e (some d) = .established ∧
    registrationTime.expected e none = .undetermined := by
  simp [registrationTime, h]

theorem extension_iff (a b c : FactStatus) (d n : Nat) (h : 30 < d) :
    registrationTime.expected ⟨a,b,c,some n⟩ (some d) = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧ n ≤ 60 ∧ d ≤ 30 + n := by
  simp [registrationTime, Nat.not_le.mpr h]
  split
  · simp_all only [reduceCtorEq, false_iff]
    omega
  · simp [FactStatus.and_eq_established_iff, and_assoc,
      show ∀ p : Bool, FactStatus.ofBool p = .established ↔ p = true by intro p; cases p <;> decide]

theorem missing_extension (d : Nat) (h : 30 < d) (k : d ≤ 90) :
    registrationTime.expected ⟨.established,.established,.established,none⟩ (some d) =
      .undetermined := by simp [registrationTime, Nat.not_le.mpr h, Nat.not_lt.mpr k]; rfl

theorem outer_limit (e : Extension) (d : Nat) (h : d > 90) :
    registrationTime.expected e (some d) = .negated := by
  simp [registrationTime, h, show ¬ d ≤ 30 by omega]

@[legal_model, legal_non_action] inductive Role where
  | founder | majorDonor | manager
  deriving DecidableEq, Repr

@[legal_model] def roles : LegalModel (List Role) :=
  ⟨{ source := ⟨.fromFamily CharityFundraising.family .v2023 14 "2",
        "慈善组织的发起人、主要捐赠人以及管理人员"⟩
     methods := [.literal]
     conclusion := "三类身份任一即可，不把普通捐赠人当然计入。"
     scopeNote := "仅用于交易回避与公开。" },
   [.founder, .majorDonor, .manager]⟩

@[legal_model] def roleTerms : LegalModel.EnumerationMapping roles where
  entries := [("发起人", [.founder]), ("主要捐赠人", [.majorDonor]), ("管理人员", [.manager])]

/-- 同一交易依次输出参与相关决策违反回避要求、未公开交易情况。
当事人身份不在本款范围或待核时，不对其作合规判断。 -/
@[legal_model] def transaction :
    LegalModel ((Role → FactStatus) → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := ⟨.fromFamily CharityFundraising.family .v2023 14 "2",
        "慈善组织的发起人、主要捐赠人以及管理人员与慈善组织发生交易行为的，不得参与慈善组织有关该交易行为的决策，有关交易情况应当向社会公开。"⟩
     methods := [.literal]
     supporting := [⟨roles.reading.source, .relatedProvision, "按交易相对人的身份确定适用范围。"⟩]
     conclusion := "与本组织交易时应回避相关决策，交易情况还须公开，两者分别核验。"
     scopeNote := "不判断交易效力、损害或处罚。"
     externalFacts := ["身份、与本组织发生交易、参与有关决策、向社会公开。"] },
   fun hasRole traded participated disclosed =>
     let covered := (roles.expected.map hasRole).foldr FactStatus.or .negated
     if covered = .established then (traded.and participated, traded.and disclosed.not)
     else (.undetermined, .undetermined)⟩

theorem independent_duties (role : Role) (p d : FactStatus) :
    transaction.expected (fun r => if r = role then .established else .negated)
        .established p d = (p, d.not) := by cases role <;> cases p <;> cases d <;> decide

theorem outside_roles (t p d : FactStatus) :
    transaction.expected (fun _ => .negated) t p d = (.undetermined, .undetermined) := by rfl

/-- 两项分别核对。每个期间输入从法定起点开始计算，以第五年届满日为零，
负数在届满日前，正数在届满日后。未能确定起点或尚未起算用 none。 -/
@[legal_model] def bars :
    LegalModel (FactStatus → Option Int → FactStatus → Option Int → FactStatus) :=
  ⟨{ source := ⟨.fromFamily CharityFundraising.family .v2023 16 "1",
        "有下列情形之一的，不得担任慈善组织的负责人："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨.fromFamily CharityFundraising.family .v2023 16 "1.2",
        "（二）因故意犯罪被判处刑罚，自刑罚执行完毕之日起未逾五年的；"⟩, .relatedProvision, "故意犯罪被判处刑罚，从刑罚执行完毕起算。"⟩,
       ⟨⟨.fromFamily CharityFundraising.family .v2023 16 "1.3",
        "（三）在被吊销登记证书或者被取缔的组织担任负责人，自该组织被吊销登记证书或者被取缔之日起未逾五年的；"⟩, .relatedProvision, "原负责人从该组织被吊销登记证书或取缔起算。"⟩]
     conclusion := "未逾包括届满日，两项中任一命中即有禁任依据。"
     scopeNote := "只查第二、三项。不推断完整资格或刑罚执行完毕前的法律效果。"
     externalFacts := ["故意犯罪被判刑、在相应组织任负责人及各自五年期间的相对日数。"] },
   fun sentenced criminalOffset formerHead organizationOffset =>
     let within := fun (offset : Option Int) => match offset with
       | none => FactStatus.undetermined
       | some d => FactStatus.ofBool (decide (d ≤ 0))
     (sentenced.and (within criminalOffset)).or (formerHead.and (within organizationOffset))⟩

theorem separate_clocks (x y : Int) :
    bars.expected .established (some x) .established (some y) = .established ↔
      x ≤ 0 ∨ y ≤ 0 := by
  by_cases hx : x ≤ 0 <;> by_cases hy : y ≤ 0 <;>
    simp [bars, hx, hy] <;> decide

theorem unknown_start (d : Int) :
    bars.expected .established none .established (some d) =
      if d ≤ 0 then .established else .undetermined := by
  by_cases h : d ≤ 0 <;> simp [bars, h] <;> decide

theorem both_starts_missing (s f : FactStatus) :
    bars.expected s none f none = .undetermined ↔
      s ≠ .negated ∨ f ≠ .negated := by cases s <;> cases f <;> decide

example : bars.expected .negated none .established (some 0) = .established ∧
    bars.expected .established (some 1) .negated none = .negated := by decide

/-- 清算后剩余财产。先判受让资格，再判本次移交是否符合对应路径。 -/
@[legal_model] structure Transfer where
  charity : FactStatus
  sameOrSimilarPurpose : FactStatus
  charterProvides : FactStatus
  /-- 仅在章程有规定时查验该规定的执行情况。 -/
  followsCharter : FactStatus
  ledByRegistrar : FactStatus
  announced : FactStatus

@[legal_model] def remainder : LegalModel (Transfer → FactStatus × FactStatus) :=
  ⟨{ source := ⟨.fromFamily CharityFundraising.family .v2023 18 "3",
        "慈善组织清算后的剩余财产，应当按照慈善组织章程的规定转给宗旨相同或者相近的慈善组织；章程未规定的，由办理其登记的民政部门主持转给宗旨相同或者相近的慈善组织，并向社会公告。"⟩
     methods := [.literal]
     conclusion := "两路均须受让人为宗旨相同或相近的慈善组织。章程未规定时另须登记民政部门主持并公告。"
     scopeNote := "限清算后的剩余财产，章程有规定时仅查依章程移交，不排除其他公开义务。"
     externalFacts := ["受让资格、宗旨关系、章程是否规定及遵循情况、主持与公告。"] },
   fun t =>
     let recipient := t.charity.and t.sameOrSimilarPurpose
     let route := match t.charterProvides with
       | .established => t.followsCharter
       | .negated => t.ledByRegistrar.and t.announced
       | .undetermined => .undetermined
     (recipient, recipient.and route)⟩

theorem transfer_iff (t : Transfer) :
    (remainder.expected t).2 = .established ↔
      (t.charity = .established ∧ t.sameOrSimilarPurpose = .established) ∧
      ((t.charterProvides = .established ∧ t.followsCharter = .established) ∨
       (t.charterProvides = .negated ∧ t.ledByRegistrar = .established ∧
        t.announced = .established)) := by
  cases h : t.charterProvides <;> simp [remainder, h, FactStatus.and_eq_established_iff]

theorem uncertain_charter (c l a : FactStatus) :
    (remainder.expected ⟨.established,.established,.undetermined,c,l,a⟩).2 =
      .undetermined := by rfl

/-- 已签订慈善信托文件，核对受托人本次报送。 -/
@[legal_model] def initialFiling : LegalModel (FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := ⟨.fromFamily CharityFundraising.family .v2023 45 "1",
        "受托人应当在慈善信托文件签订之日起七日内，将相关文件向受托人所在地县级以上人民政府民政部门备案。"⟩
     methods := [.literal]
     conclusion := "从文件签订起七日内向受托人所在地县级以上人民政府民政部门报送相关文件。"
     scopeNote := "仅查本次报送的去向及期限，不判断税收待遇。"
     externalFacts := ["相关文件是否报至法定部门、自签订起计入日数。"] },
   fun localOffice days => localOffice.and (match days with
     | none => .undetermined
     | some d => .ofBool (decide (d ≤ 7)))⟩

theorem initial_iff (o : FactStatus) (d : Nat) :
    initialFiling.expected o (some d) = .established ↔ o = .established ∧ d ≤ 7 := by
  by_cases h : d ≤ 7 <;> cases o <;> simp [initialFiling, h] <;> decide

/-- 分开核对委托人的变更权限与实际变更后新受托人的重新备案义务。
第三个输入表示已经发生有效变更，不能从变更事由推定。 -/
@[legal_model] def replacement :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Option Nat →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨.fromFamily CharityFundraising.family .v2023 48 "1",
        "慈善信托的受托人违反信托义务或者难以履行职责的，委托人可以变更受托人。变更后的受托人应当自变更之日起七日内，将变更情况报原备案的民政部门重新备案。"⟩
     methods := [.literal]
     conclusion := "违反信托义务或难以履职均可触发委托人变更权。变更后由新受托人向原备案部门七日内重新备案。"
     scopeNote := "依次输出本条变更事由、重新备案义务、该义务已触发且本次报送符合要求。不判断其他变更依据。"
     externalFacts := ["违反义务、难以履职、已变更、新受托人向原备案民政部门报送变更情况、自变更起计入日数。"] },
   fun breach difficulty changed originalOffice days =>
     (breach.or difficulty, changed, changed.and (originalOffice.and (match days with
       | none => .undetermined
       | some d => .ofBool (decide (d ≤ 7)))))⟩

theorem change_grounds (b f c o : FactStatus) (d : Option Nat) :
    (replacement.expected b f c o d).1 = .established ↔
      b = .established ∨ f = .established := by
  change b.or f = _ ↔ _
  cases b <;> cases f <;> decide

theorem refiling_iff (b f c o : FactStatus) (d : Nat) :
    (replacement.expected b f c o (some d)).2.2 = .established ↔
      c = .established ∧ o = .established ∧ d ≤ 7 := by
  by_cases h : d ≤ 7 <;> simp [replacement, FactStatus.and_eq_established_iff, h, FactStatus.ofBool]

theorem power_without_change (b o : FactStatus) (d : Option Nat) :
    replacement.expected b .established .negated o d =
      (.established, .negated, .negated) := by cases b <;> rfl

theorem missing_filing_days (b f : FactStatus) :
    initialFiling.expected .established none = .undetermined ∧
    (replacement.expected b f .established .established none).2 =
      (.established, .undetermined) := by exact ⟨rfl, rfl⟩

/-- 应急公开募捐开始后，分别核对补办义务及是否已按期补办。 -/
@[legal_model] def emergency :
    LegalModel (FactStatus → FactStatus → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := ⟨.fromFamily CharityFundraising.family .v2023 73 "1",
        "为应对重大突发事件开展公开募捐，无法在募捐活动前办理募捐方案备案的，应当在活动开始后十日内补办备案手续。"⟩
     methods := [.literal]
     conclusion := "为应对重大突发事件公开募捐且事前无法备案才触发本条，十日从活动开始后计算。"
     scopeNote := "限已开始的公开募捐，不判断一般备案义务。"
     externalFacts := ["应对重大突发事件、事前无法办理方案备案、补办时计入日数。"] },
   fun response unable days =>
     let duty := response.and unable
     (duty, duty.and (match days with
       | none => .undetermined
       | some d => .ofBool (decide (d ≤ 10))))⟩

theorem emergency_iff (r u : FactStatus) (d : Nat) :
    (emergency.expected r u (some d)).2 = .established ↔
      (r = .established ∧ u = .established) ∧ d ≤ 10 := by
  by_cases h : d ≤ 10 <;> simp [emergency, FactStatus.and_eq_established_iff, h, FactStatus.ofBool]

theorem missing_supplement (r u : FactStatus) :
    (emergency.expected r u none).2 = .undetermined ↔
      r ≠ .negated ∧ u ≠ .negated := by cases r <;> cases u <;> decide

-- 防止期限计算未变而引文误指相邻条款。同步核对列举依据的款项位置。
example :
    [requirements.reading, decision.reading, registrationTime.reading, roles.reading,
     transaction.reading, bars.reading, remainder.reading, initialFiling.reading,
     replacement.reading, emergency.reading].map
      (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
    [(9,"1"), (10,"1"), (10,"3"), (14,"2"), (14,"2"), (16,"1"),
     (18,"3"), (45,"1"), (48,"1"), (73,"1")] := by decide

example :
    (requirements.reading.supporting ++ bars.reading.supporting).map
      (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
    [(9,"1.1"), (9,"1.2"), (9,"1.3"), (9,"1.4"), (9,"1.5"), (9,"1.6"),
     (9,"1.7"), (16,"1.2"), (16,"1.3")] := by decide

end CnLaw.Semantics.Charity.Governance
