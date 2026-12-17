import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.VotingThreshold
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitutional.PublicOffice.Deliberation

/-!
# 《中华人民共和国人民法院组织法》审判组织与权限
2018年修订，2019-01-01施行。https://xzfy.moj.gov.cn/c/2021-01-06/487594.shtml
第15、19条区分规定权与裁判归属，第29、30条核审理形式和主持人，
第36至39条从会议到决定，第43条核地方院长产生程序。
每次只查同一法院、案件或会议。事实未核用未定，人数未核用 none。
-/
namespace CnLaw.Semantics.CourtOrganization.Adjudication
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-- 专门法院的制度事项。任免指任免规则的制定权限。 -/
@[legal_model, legal_non_action] inductive Matter where
  | establishment | organization | powers | judicialPersonnel
  deriving DecidableEq

@[legal_model] def matters : LegalModel (List Matter) :=
  ⟨{ source := .inEdition ⟨"cn_02_003", "2019-01-01"⟩ 15 "2"
        "专门人民法院的设置、组织、职权和法官任免"
     methods := [.literal]
     conclusion := "四类事项共用后句的规定机关。"
     scopeNote := "限专门人民法院。" },
   [.establishment, .organization, .powers, .judicialPersonnel]⟩

@[legal_model] def matterTerms : LegalModel.EnumerationMapping matters where
  entries := [("设置", [.establishment]), ("组织", [.organization]),
    ("职权", [.powers]), ("法官任免", [.judicialPersonnel])]

@[legal_model] def ruleMakers : LegalModel (List OrgId) :=
  ⟨{ source := matters.reading.source.atPosition 15 "2" "由全国人民代表大会常务委员会规定。"
     methods := [.literal]
     conclusion := "本款规定权归全国人大常委会。"
     scopeNote := "不据此直接任免具体法官。" }, [npcscOrgId]⟩

@[legal_model] def makerTerms : LegalModel.EnumerationMapping ruleMakers where
  entries := [("全国人民代表大会常务委员会", [npcscOrgId])]

@[legal_model, legal_organization_use] def makerRefs : OrganizationReferences makerTerms :=
  ⟨fun id => some (.organization id)⟩

@[legal_model] def regulation : LegalModel (FactStatus → Matter → Option OrgId → FactStatus) :=
  ⟨{ source := matters.reading.source.atPosition 15 "2"
        "专门人民法院的设置、组织、职权和法官任免，由全国人民代表大会常务委员会规定。"
     methods := [.literal]
     conclusion := "仅在确认属于专门法院后核对规定机关。"
     scopeNote := "只检验本款授权，其他法院另核。"
     externalFacts := ["法院属性、所涉事项与拟核机关身份。"] },
   fun specialized subject issuer =>
     match specialized, issuer with
     | .established, some id =>
       .ofBool (matters.expected.contains subject && ruleMakers.expected.contains id)
     | _, _ => .undetermined⟩

theorem regulation_authority (m : Matter) (s : FactStatus) :
    regulation.expected .established m (some npcscOrgId) = .established ∧
    regulation.expected .established m (some npcOrgId) = .negated ∧
    regulation.expected s m none = .undetermined := by
  cases m <;> cases s <;> decide

/-- 巡回法庭两类裁判，保留文种。 -/
@[legal_model, legal_non_action] inductive Instrument where
  | judgment | ruling
  deriving DecidableEq

@[legal_model] def instruments : LegalModel (List Instrument) :=
  ⟨{ source := matters.reading.source.atPosition 19 "2" "巡回法庭的判决和裁定"
     methods := [.literal]
     conclusion := "归属规则明列判决和裁定。"
     scopeNote := "不推广至其他文书。" }, [.judgment, .ruling]⟩

@[legal_model] def instrumentTerms : LegalModel.EnumerationMapping instruments where
  entries := [("判决", [.judgment]), ("裁定", [.ruling])]

@[legal_model] def attribution :
    LegalModel (FactStatus → Option Instrument → Option (OrgId × Instrument)) :=
  ⟨{ source := matters.reading.source.atPosition 19 "2"
        "巡回法庭的判决和裁定即最高人民法院的判决和裁定。"
     methods := [.literal]
     conclusion := "确认来自最高人民法院巡回法庭时，裁判归最高人民法院且文种不变。"
     scopeNote := "无此归属依据时不推断实际裁判法院。"
     externalFacts := ["作出裁判的法庭、文种。"] },
   fun circuit kind =>
     match circuit, kind with
     | .established, some k => some (supremeCourtOrgId, k)
     | _, _ => none⟩

theorem circuit_result (c : FactStatus) (k : Option Instrument) :
    (attribution.expected c k = none ↔ c ≠ .established ∨ k = none) ∧
    ∀ d, attribution.expected .established (some d) = some (supremeCourtOrgId, d) := by
  cases c <;> cases k <;> simp [attribution]

/-- 两种审理形式。 -/
@[legal_model, legal_non_action] inductive Bench where
  | panel | sole
  deriving DecidableEq

@[legal_model] def benches : LegalModel (List Bench) :=
  ⟨{ source := matters.reading.source.atPosition 29 "1" "由合议庭或者法官一人独任审理。"
     methods := [.literal]
     conclusion := "区分合议庭与独任法官。"
     scopeNote := "本款不划定案件范围。" }, [.panel, .sole]⟩

@[legal_model] def benchTerms : LegalModel.EnumerationMapping benches where
  entries := [("合议庭", [.panel]), ("法官一人独任", [.sole])]

/-- 同一审判组织的法官数、人民陪审员数已核清，且无其他成员。 -/
@[legal_model] def formation : LegalModel (Bench → Nat → Nat → FactStatus → FactStatus) :=
  ⟨{ source := benches.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨matters.reading.source.atPosition 29 "2" "合议庭和法官独任审理的案件范围由法律规定。", .relatedProvision, "个案范围另核。"⟩,
       ⟨matters.reading.source.atPosition 30 "1" "合议庭由法官组成，或者由法官和人民陪审员组成，成员为三人以上单数。", .relatedProvision, "调用既有合议庭人数规则。"⟩]
     conclusion := "所选形式须同时满足人数和个案法律范围。"
     scopeNote := "不代替诉讼法及陪审规则审查。"
     externalFacts := ["成员分类计数、个案是否在所选形式的法定范围内。"] },
   fun bench j a allowed =>
     let shape := match bench with
       | .sole => decide (j = 1 ∧ a = 0)
       | .panel => PublicOffice.CourtPanel.composition j a
     (FactStatus.ofBool shape).and allowed⟩

theorem sole_iff (j a : Nat) (f : FactStatus) :
    formation.expected .sole j a f = .established ↔ j = 1 ∧ a = 0 ∧ f = .established := by
  have yes (v : Bool) : FactStatus.ofBool v = .established ↔ v = true := by cases v <;> decide
  simp [formation, FactStatus.and_eq_established_iff, yes, and_assoc]

theorem panel_needs_scope (j a : Nat) (h : PublicOffice.CourtPanel.composition j a) :
    formation.expected .panel j a .undetermined = .undetermined ∧
    formation.expected .sole j a .established = .negated := by
  have n := (PublicOffice.CourtPanel.parity_iff j a).mp h
  have bad : ¬ (j = 1 ∧ a = 0) := by omega
  simp only [formation, h, decide_eq_false bad]
  decide

/-- 已有一位参审法官被指定。分别核其本人和其余参审法官中是否有院长或庭长。 -/
@[legal_model] def chair : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := matters.reading.source.atPosition 30 "2"
        "合议庭由一名法官担任审判长。院长或者庭长参加审理案件时，由自己担任审判长。"
     methods := [.literal]
     conclusion := "有院庭长参审时，普通法官不能代任。多位院庭长同庭时不推定谁优先。"
     scopeNote := "只核一名参审法官担任审判长的身份限制，不核指定程序。"
     externalFacts := ["指定法官是否为院庭长、其余参审法官中是否有院庭长。"] },
   fun self other =>
     match self, other with
     | _, .negated => .established
     | .negated, .established => .negated
     | _, _ => .undetermined⟩

theorem competing_chairs (s : FactStatus) :
    chair.expected s .negated = .established ∧
    chair.expected .negated .established = .negated ∧
    chair.expected .established .established = .undetermined := by cases s <;> decide

/-- 专业委员会会议与审判委员会全体会议。 -/
@[legal_model, legal_non_action] inductive Meeting where
  | plenary | specialist
  deriving DecidableEq

@[legal_model] def meetings : LegalModel (List Meeting) :=
  ⟨{ source := matters.reading.source.atPosition 36 "2" "审判委员会会议分为全体会议和专业委员会会议。"
     methods := [.literal]
     conclusion := "两种会议分别核定成员。"
     scopeNote := "专业委员会会议不同于专业法官会议。" }, [.plenary, .specialist]⟩

@[legal_model] def meetingTerms : LegalModel.EnumerationMapping meetings where
  entries := [("全体会议", [.plenary]), ("专业委员会会议", [.specialist])]

/-- 第三款只例示两个专业方向，“等”保留其他方向。 -/
@[legal_model, legal_non_action] inductive Specialty where
  | criminal | civilAdministrative | further
  deriving DecidableEq

@[legal_model] def specialties : LegalModel (List Specialty) :=
  ⟨{ source := matters.reading.source.atPosition 36 "3" "刑事审判、民事行政审判等专业委员会会议"
     methods := [.literal]
     conclusion := "等字表示还有其他专业方向。"
     scopeNote := "未明列的专业不能仅凭等字认定符合分工。" },
   [.criminal, .civilAdministrative, .further]⟩

@[legal_model] def specialtyTerms : LegalModel.EnumerationMapping specialties where
  entries := [("刑事审判", [.criminal]), ("民事行政审判", [.civilAdministrative]), ("等", [.further])]

@[legal_model] def specialistBasis : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := matters.reading.source.atPosition 36 "3"
        "中级以上人民法院根据审判工作需要，可以按照审判委员会委员专业和工作分工，召开刑事审判、民事行政审判等专业委员会会议。"
     methods := [.literal]
     conclusion := "中级计入层级范围，同时查工作需要及专业和分工依据。"
     scopeNote := "仅问能否援引本款，例示专业不封闭，不推出必须召开。"
     externalFacts := ["是否中级以上、审判工作需要、是否按委员专业和工作分工。"] },
   fun level need division => level.and (need.and division)⟩

theorem specialist_iff (l n d : FactStatus) :
    specialistBasis.expected l n d = .established ↔
      l = .established ∧ n = .established ∧ d = .established := by
  cases l <;> cases n <;> cases d <;> decide

/-- 每类会议分别提供已核定的成员总数和实际出席成员数。列席者不计入。 -/
@[legal_model] def attendance :
    LegalModel (Meeting → (Meeting → Option (Nat × Nat)) → FactStatus) :=
  ⟨{ source := matters.reading.source.atPosition 38 "1"
        "审判委员会召开全体会议和专业委员会会议，应当有其组成人员的过半数出席。"
     methods := [.literal, .systematic]
     supporting := [⟨meetings.reading.source, .relatedProvision, "其组成人员按相应会议区分。"⟩]
     conclusion := "出席人数严格超过本次会议所属全体成员的一半。"
     scopeNote := "只判出席比例，不核组成是否合法、是否形成决议。"
     assumptions := ["零基数或出席超过总数视为数据待核。"]
     externalFacts := ["按会议类型分别查明人数。"] },
   fun m counts =>
     match counts m with
     | none => .undetermined
     | some (n, p) =>
       if n = 0 ∨ p > n then .undetermined
       else .ofBool (VotingThreshold.strictHalf.meets p n)⟩

theorem attendance_unknown (m : Meeting) (c : Meeting → Option (Nat × Nat)) :
    attendance.expected m c = .undetermined ↔
      c m = none ∨ ∃ n p, c m = some (n,p) ∧ (n = 0 ∨ n < p) := by
  simp only [attendance]
  cases h : c m with
  | none => simp
  | some pair =>
    obtain ⟨n,p⟩ := pair
    cases ht : VotingThreshold.strictHalf.meets p n <;> simp [FactStatus.ofBool, and_assoc] <;> grind

theorem quorum_iff (m : Meeting) (c : Meeting → Option (Nat × Nat)) (n p : Nat)
    (h : c m = some (n,p)) :
    attendance.expected m c = .established ↔ n / 2 + 1 ≤ p ∧ p ≤ n := by
  simp [attendance, h, FactStatus.ofBool, VotingThreshold.strictHalf,
    VotingThreshold.RatioThreshold.meets]
  split
  · simp; omega
  · split <;> simp_all <;> omega

/-- 偶数基数下半数前后各一人。 -/
theorem half_boundary (m : Meeting) (k : Nat) (hk : 0 < k) :
    attendance.expected m (fun _ => some (2*k,k-1)) = .negated ∧
    attendance.expected m (fun _ => some (2*k,k)) = .negated ∧
    attendance.expected m (fun _ => some (2*k,k+1)) = .established := by
  simp [attendance, FactStatus.ofBool, VotingThreshold.strictHalf,
    VotingThreshold.RatioThreshold.meets, show 2*k ≠ 0 by omega,
    show ¬ k - 1 > 2*k by omega, show ¬ k > 2*k by omega,
    show ¬ k+1 > 2*k by omega, show ¬ 2*k < 2*(k-1) by omega,
    show 2*k < 2*(k+1) by omega]

/-- 同样出席 k+1 人，专业会成员 2k+1 人，全会成员 2k+3 人。 -/
theorem different_bases (k : Nat) :
    let counts : Meeting → Option (Nat × Nat) := fun
      | .specialist => some (2*k+1,k+1)
      | .plenary => some (2*k+3,k+1)
    attendance.expected .specialist counts = .established ∧
    attendance.expected .plenary counts = .negated := by
  simp [attendance, FactStatus.ofBool, VotingThreshold.strictHalf,
    VotingThreshold.RatioThreshold.meets] <;> grind

/-- 第二项的案件类型。具体评价由外部给出。 -/
@[legal_model, legal_non_action] inductive Feature where
  | major | difficult | complex
  deriving DecidableEq

@[legal_model] def features : LegalModel (List Feature) :=
  ⟨{ source := matters.reading.source.atPosition 37 "1.2" "重大、疑难、复杂案件"
     methods := [.literal]
     conclusion := "逐项记录案件特征。"
     scopeNote := "不拟定量化分级标准。" }, [.major, .difficult, .complex]⟩

@[legal_model] def featureTerms : LegalModel.EnumerationMapping features where
  entries := [("重大", [.major]), ("疑难", [.difficult]), ("复杂", [.complex])]

@[legal_model] def legalIssue : LegalModel ((Feature → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := matters.reading.source.atPosition 37 "1.2" "讨论决定重大、疑难、复杂案件的法律适用；"
     methods := [.literal]
     conclusion := "并列特征按任一成立读取，仍须议题属于法律适用。"
     scopeNote := "只判第二项职能，不推导强制提交或排除其他项。"
     externalFacts := ["各特征及议题性质。"] },
   fun f law => law.and ((f .major).or ((f .difficult).or (f .complex)))⟩

theorem legal_issue_iff (f : Feature → FactStatus) (l : FactStatus) :
    legalIssue.expected f l = .established ↔ l = .established ∧
      (f .major = .established ∨ f .difficult = .established ∨ f .complex = .established) := by
  simp only [legalIssue]
  cases l <;> cases f .major <;> cases f .difficult <;> cases f .complex <;> decide

/-- 再审议题比巡回法庭裁判归属多列调解书。 -/
@[legal_model, legal_non_action] inductive ReviewDocument where
  | judgment | ruling | mediation
  deriving DecidableEq

@[legal_model] def reviewDocuments : LegalModel (List ReviewDocument) :=
  ⟨{ source := matters.reading.source.atPosition 37 "1.3" "判决、裁定、调解书"
     methods := [.literal]
     conclusion := "调解书也在第三项内。"
     scopeNote := "不将文种等同于再审事由。" }, [.judgment, .ruling, .mediation]⟩

@[legal_model] def reviewTerms : LegalModel.EnumerationMapping reviewDocuments where
  entries := [("判决", [.judgment]), ("裁定", [.ruling]), ("调解书", [.mediation])]

@[legal_model] def reopening :
    LegalModel (Option ReviewDocument → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := matters.reading.source.atPosition 37 "1.3"
        "讨论决定本院已经发生法律效力的判决、裁定、调解书是否应当再审；"
     methods := [.literal]
     conclusion := "限本院已生效的明列文书，不要求另具第二项特征。"
     scopeNote := "仅问有无本项讨论职能，不判应否再审。"
     externalFacts := ["文种、本院作出、已经生效。"] },
   fun doc own effective =>
     let listed := match doc with
       | some d => FactStatus.ofBool (reviewDocuments.expected.contains d)
       | none => FactStatus.undetermined
     listed.and (own.and effective)⟩

theorem reopening_iff (doc : Option ReviewDocument) (o e : FactStatus) :
    reopening.expected doc o e = .established ↔
      doc ≠ none ∧ o = .established ∧ e = .established := by
  cases doc with
  | none => cases o <;> cases e <;> decide
  | some d => cases d <;> cases o <;> cases e <;> decide

theorem separate_agendas (l : FactStatus) :
    legalIssue.expected (fun _ => .negated) l = .negated ∧
    reopening.expected (some .mediation) .established .established = .established ∧
    reopening.expected none .established .established = .undetermined := by
  cases l <;> decide

/-- 申请和批准使用同一程序内的先后序号，未查清先后时不填。 -/
@[legal_model] def referral : LegalModel (FactStatus → Option (Nat × Nat) → FactStatus) :=
  ⟨{ source := matters.reading.source.atPosition 39 "1"
        "合议庭认为案件需要提交审判委员会讨论决定的，由审判长提出申请，院长批准。"
     methods := [.literal]
     conclusion := "合议庭认为有需要时，核对审判长申请先于院长批准。"
     scopeNote := "只查已经辨明两行为主体的这一路径。其他提请途径另核。"
     assumptions := ["序号表示事件顺序，同号表示顺序无法区分。"]
     externalFacts := ["合议庭判断、审判长申请与院长批准的先后。"] },
   fun need steps =>
     match need, steps with
     | .established, some (a,b) =>
       if a < b then .established else if a = b then .undetermined else .negated
     | _, _ => .undetermined⟩

theorem referral_order (k : Nat) (n : FactStatus) :
    referral.expected .established (some (k,k+1)) = .established ∧
    referral.expected .established (some (k+1,k)) = .negated ∧
    referral.expected .established (some (k,k)) = .undetermined ∧
    referral.expected n none = .undetermined := by
  cases n <;> simp [referral, show ¬ k+1 < k by omega]

@[legal_model] def execution : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := matters.reading.source.atPosition 39 "2" "审判委员会的决定，合议庭应当执行。"
     methods := [.literal]
     conclusion := "已有适用决定且合议庭未执行，才确认存在待执行事项。"
     scopeNote := "不以内部意见分歧推断决定成立或失效。"
     externalFacts := ["本案现有应适用的决定、合议庭是否已执行。"] },
   fun decision done => decision.and done.not⟩

@[legal_model] def disclosure :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := matters.reading.source.atPosition 39 "3"
        "审判委员会讨论案件的决定及其理由应当在裁判文书中公开，法律规定不公开的除外。"
     methods := [.literal]
     conclusion := "除法定例外，裁判文书缺决定或缺理由均未满足公开要求。"
     scopeNote := "只查本款公开义务有无欠缺，不推定例外本身产生禁止。"
     externalFacts := ["案件决定、法定不公开例外、文书是否载明决定及理由。"] },
   fun decision exception result reasons =>
     (decision.and exception.not).and (result.and reasons).not⟩

theorem execution_pending (d e : FactStatus) :
    execution.expected d e = .established ↔ d = .established ∧ e = .negated := by
  cases d <;> cases e <;> decide

theorem disclosure_gap (x r s : FactStatus) :
    disclosure.expected .established x r s = .established ↔
    x = .negated ∧ (r = .negated ∨ s = .negated) := by
  cases x <;> cases r <;> cases s <;> decide

theorem separate_duties (r : FactStatus) :
    execution.expected .established .negated = .established ∧
    disclosure.expected .established .established r .negated = .negated ∧
    disclosure.expected .established .undetermined r .negated = .undetermined := by
  cases r <;> decide

/-- 在已确认的地方各级人民法院中分别核对两款的产生路径。 -/
@[legal_model] def ordinaryElection : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := matters.reading.source.atPosition 43 "1" "地方各级人民法院院长由本级人民代表大会选举"
     methods := [.systematic]
     supporting := [⟨matters.reading.source.atPosition 43 "2"
       "在省、自治区内按地区设立的和在直辖市内设立的中级人民法院院长，由省、自治区、直辖市人民代表大会常务委员会根据主任会议的提名决定任免",
       .relatedProvision, "本级选举的一般路径须区分第二款情形。"⟩]
     conclusion := "不属第二款的地方院长，核本级人民代表大会选举。"
     scopeNote := "仅判第一款路径，不能用于专门法院。"
     externalFacts := ["是否属于第二款中级法院、是否经本级人民代表大会选举。"] },
   fun special elected => special.not.and elected⟩

@[legal_model] def specialAppointment :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := matters.reading.source.atPosition 43 "2"
        "在省、自治区内按地区设立的和在直辖市内设立的中级人民法院院长，由省、自治区、直辖市人民代表大会常务委员会根据主任会议的提名决定任免"
     methods := [.literal]
     conclusion := "两类中级法院均须核主任会议提名和对应省级人大常委会据此决定。"
     scopeNote := "只查院长任免的本款路径。"
     externalFacts := ["是否属本款中级法院、主任会议提名、对应常委会的任免决定。"] },
   fun special nomination resolution => special.and (nomination.and resolution)⟩

theorem distinct_routes (s e n r : FactStatus) :
    (ordinaryElection.expected s e = .established ↔
      s = .negated ∧ e = .established) ∧
    (specialAppointment.expected s n r = .established ↔
      s = .established ∧ n = .established ∧ r = .established) := by
  constructor
  · cases s <;> cases e <;> decide
  · cases s <;> cases n <;> cases r <;> decide

example : specialAppointment.expected .established .undetermined .established =
    .undetermined := by decide

-- 独立核对条款位置，防止修订判断时误移主引文或辅助依据。
example :
    [matters.reading, ruleMakers.reading, regulation.reading, instruments.reading,
     attribution.reading, benches.reading, formation.reading, chair.reading,
     meetings.reading, specialties.reading, specialistBasis.reading, attendance.reading,
     features.reading, legalIssue.reading, reviewDocuments.reading, reopening.reading,
     referral.reading, execution.reading, disclosure.reading, ordinaryElection.reading,
     specialAppointment.reading].map (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
    [(15,"2"), (15,"2"), (15,"2"), (19,"2"), (19,"2"), (29,"1"), (29,"1"), (30,"2"),
     (36,"2"), (36,"3"), (36,"3"), (38,"1"), (37,"1.2"), (37,"1.2"), (37,"1.3"),
     (37,"1.3"), (39,"1"), (39,"2"), (39,"3"), (43,"1"), (43,"2")] := by decide

example :
    (formation.reading.supporting ++ ordinaryElection.reading.supporting).map
      (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
    [(29,"2"), (30,"1"), (43,"2")] := by decide

example : makerRefs.referent npcscOrgId = some (.organization npcscOrgId) := by decide

end CnLaw.Semantics.CourtOrganization.Adjudication
