import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国对外贸易法》进出口管理、调查与贸易救济
2025-12-27 修订，2026-03-01 施行。商务部公布文本见
https://www.mofcom.gov.cn/zfxxgk/gkml/art/2025/art_fdc193e921ce4a298fe46e85c242b54e.html

第18、29条选项判断采取措施的事由，第17、21条查同一交易实际受何种管理。
第41、42条区分调查权限与程序，第45、47、48条只判国家可采取措施的实体要件。
每个输入均针对同一对象、同一方向和同一时点，事实有争议时填未定。
否定仅指所问条件不成立，不裁判其他依据、处罚、合同效力或最终通关结果。
-/

namespace CnLaw.Semantics.Economic.ForeignTrade.ControlsAndRemedies
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取的确证条件，供各条拆分备选事实"] private theorem either_yes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 国家可以采取措施的部分事由 -/

@[legal_model] def goodsGround : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
    FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_020", "2025-12-27"⟩ 18 "1.4"
       "（四）国内供应短缺或者为有效保护可能用竭的自然资源的；"
     supporting := [⟨.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 18 "1.7"
       "（七）为建立或者加快建立国内特定产业的；", .relatedProvision, "建立产业为另一独立目的。"⟩,
       ⟨.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 18 "1"
       "国家基于下列原因，可以禁止或者限制有关货物、技术进出口，或者采取其他必要的措施：", .relatedProvision, "有关货物、技术的措施权限。"⟩]
     methods := [.literal]
     conclusion := "供应短缺或有效保护可能用竭资源的目的均可单独成立，建立和加快建立国内特定产业亦各自足够。"
     scopeNote := "仅查第4、7项，不确定具体禁限措施或目录归属。"
     externalFacts := ["国内供应短缺、保护目的与资源性质、建立或加快建立国内特定产业的目的。"] },
   fun shortage conserve establish accelerate =>
     (shortage.or conserve).or (establish.or accelerate)⟩

theorem goods_ground_iff (s c e a : FactStatus) :
    goodsGround.expected s c e a = .established ↔
      (s = .established ∨ c = .established) ∨ (e = .established ∨ a = .established) := by
  simp only [goodsGround, either_yes]

@[legal_model] def serviceGround : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_020", "2025-12-27"⟩ 29 "1.3"
       "（三）为建立或者加快建立国内特定服务产业的；"
     supporting := [⟨.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 29 "1.4"
       "（四）为保障国家外汇收支平衡的；", .relatedProvision, "外汇收支平衡目的可独立成立。"⟩,
       ⟨.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 29 "1"
       "国家基于下列原因，可以禁止或者限制有关的国际服务贸易，或者采取其他必要的措施：", .relatedProvision, "国际服务贸易的措施权限。"⟩]
     methods := [.literal]
     conclusion := "建立或加快建立的目的须指向国内特定服务产业。"
     scopeNote := "只问第3、4项，不以货物供应短缺替代服务产业目的。"
     externalFacts := ["分别核定两种服务产业目的及保障国家外汇收支平衡的目的。"] },
   fun establish accelerate balance => (establish.or accelerate).or balance⟩

theorem service_ground_iff (e a b : FactStatus) :
    serviceGround.expected e a b = .established ↔
      (e = .established ∨ a = .established) ∨ b = .established := by
  simp only [serviceGround, either_yes]

/-! ## 自动许可、备案与限制进出口许可 -/

/-- 分别核对主管部门或受托机构的应许可义务和海关验放的凭证条件。 -/
@[legal_model] def automatic :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_020", "2025-12-27"⟩ 17 "2"
       "实行自动许可的进出口货物，收货人、发货人在办理海关报关手续前提出自动许可申请的，国务院对外贸易主管部门或者其委托的机构应当予以许可；海关凭提交的自动许可证明，办理验放手续。"
     supporting := [⟨.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 17 "1"
       "国务院对外贸易主管部门基于监测进出口情况的需要，可以对部分自由进出口的货物实行进出口自动许可并发布其目录。", .relatedProvision, "须核实该自由进出口货物确已实行自动许可。"⟩]
     methods := [.literal]
     conclusion := "收货人或发货人报关前申请触发应许可义务，验放另查证明提交。"
     scopeNote := "申请人身份不符或不明时不判其申请效果。未满足时间条件不推出应拒绝。"
     externalFacts := ["实行自动许可、申请人身份、报关前提出申请、已提交自动许可证明。"] },
   fun covered party prior proof =>
     (if party = .established then covered.and prior else .undetermined, covered.and proof)⟩

theorem automatic_iff (c p t d : FactStatus) :
    (automatic.expected c p t d).1 = .established ↔
      p = .established ∧ c = .established ∧ t = .established := by
  by_cases h : p = .established <;> simp [automatic, h, FactStatus.and_eq_established_iff]

theorem proof_separate (t d : FactStatus) :
    automatic.expected .established .established t d = (t, d) := by
  simp [automatic, FactStatus.established_and]

example (c t d : FactStatus) :
    automatic.expected c .negated t d = (.undetermined, c.and d) := by rfl

/-- 以同一技术进出口合同为单位，分别问备案义务、法定去向是否已满足。 -/
@[legal_model] def filing :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_020", "2025-12-27"⟩ 17 "3"
       "进出口属于自由进出口的技术，应当向国务院对外贸易主管部门或者其委托的机构办理合同备案登记。"
     supporting := [⟨.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 21 "1"
       "国家对限制进出口的货物，实行配额、许可证等方式管理；对限制进出口的技术，实行许可证管理。", .relatedProvision, "同笔技术交易若同时报作自由和限制，先复核分类。"⟩]
     methods := [.literal]
     conclusion := "自由进出口技术须备案，向主管部门或受托机构办理均可。"
     scopeNote := "自由与限制的分类证据冲突时两问均未定。第二问只核备案路径，不认定迟延。"
     externalFacts := ["自由、限制分类及向两个法定去向办理备案的事实。"] },
   fun free restricted central delegated =>
     if free = .established ∧ restricted = .established then (.undetermined, .undetermined)
     else (free, free.and (central.or delegated))⟩

theorem filing_route (c d : FactStatus) :
    (filing.expected .established .negated c d).2 = .established ↔
      c = .established ∨ d = .established := by
  simp [filing, FactStatus.established_and, either_yes]

@[legal_model] def management : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_020", "2025-12-27"⟩ 21 "1"
       "国家对限制进出口的货物，实行配额、许可证等方式管理；"
     methods := [.literal]
     conclusion := "限制货物按配额或许可证管理均落入明列方式，等字保留其他方式。"
     scopeNote := "仅识别明列方式，不将关税配额自动算作本款配额。"
     externalFacts := ["货物受限及实际配额、许可证管理。"] },
   fun goods quota licence => goods.and (quota.or licence)⟩

@[legal_model] def technology : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_020", "2025-12-27"⟩ 21 "1"
       "对限制进出口的技术，实行许可证管理。"
     supporting := [⟨filing.reading.source, .relatedProvision, "自由技术另走备案路径。"⟩]
     methods := [.literal]
     conclusion := "技术受限即有许可证管理要求。"
     scopeNote := "同一交易的分类冲突须复核，不把合同备案当作许可。"
     externalFacts := ["技术自由和受限分类。"] },
   fun free tech => if free = .established ∧ tech = .established then .undetermined else tech⟩

theorem technology_conflict (c d : FactStatus) :
    filing.expected .established .established c d = (.undetermined, .undetermined) ∧
    technology.expected .established .established = .undetermined := ⟨rfl, rfl⟩

theorem ground_without_control (c e a : FactStatus) :
    goodsGround.expected .established c e a = .established ∧
    management.expected .negated .negated .negated = .negated := by
  exact ⟨by cases c <;> cases e <;> cases a <;> rfl, rfl⟩

@[legal_model] def permission :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_020", "2025-12-27"⟩ 21 "2"
       "实行配额、许可证管理的货物、技术，应当按照国务院规定经国务院对外贸易主管部门或者经其会同国务院其他有关部门许可，方可进口或者出口。"
     supporting := [⟨management.reading.source, .relatedProvision, "核定管理方式后再查许可。"⟩,
       ⟨technology.reading.source, .relatedProvision, "限制技术的许可证要求。"⟩]
     methods := [.literal]
     conclusion := "对实行配额或许可证管理的交易，须有主管部门单独或会同有关部门依国务院规定作出的许可。"
     scopeNote := "只判断本款许可条件适用且满足，不判断其他进出口条件。"
     externalFacts := ["实际受本款管理、按规定单独许可或共同许可。"] },
   fun managed alone joint => managed.and (alone.or joint)⟩

theorem goods_permission_iff (g q l a j : FactStatus) :
    permission.expected (management.expected g q l) a j = .established ↔
      (g = .established ∧ (q = .established ∨ l = .established)) ∧
      (a = .established ∨ j = .established) := by
  simp only [permission, management, FactStatus.and_eq_established_iff, either_yes]

theorem quota_without_permission (l : FactStatus) :
    permission.expected (management.expected .established .established l)
      .negated .negated = .negated := by cases l <;> rfl

theorem restricted_technology (c d a j : FactStatus) :
    filing.expected .negated .established c d = (.negated, .negated) ∧
    permission.expected (technology.expected .negated .established) a j = a.or j := by
  exact ⟨rfl, FactStatus.established_and _⟩

/-! ## 救济调查的启动和公告 -/

@[legal_model] def inquiry :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_020", "2025-12-27"⟩ 41 "1.3"
       "（三）为确定是否应当依法采取反倾销、反补贴或者保障措施等对外贸易救济措施，需要调查的事项；"
     supporting := [⟨.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 41 "1"
       "为了维护对外贸易秩序，国务院对外贸易主管部门可以自行或者会同国务院其他有关部门，依照法律、行政法规的规定对下列事项进行调查：", .relatedProvision, "目的、发起机关和法律依据均受统领句限定。"⟩]
     methods := [.literal]
     conclusion := "为维护秩序依法调查救济所需事项，主管部门可以自行或会同其他有关部门开展。"
     scopeNote := "只问第3项。未确认主管部门参与时不判其他机关权限。"
     externalFacts := ["维护秩序且依法律、行政法规规定、为确定救济而需调查、主管部门自行或会同调查。"] },
   fun lawful needed alone joint =>
     if alone.or joint = .established then lawful.and needed else .undetermined⟩

theorem inquiry_iff (l n a j : FactStatus) :
    inquiry.expected l n a j = .established ↔
      (a = .established ∨ j = .established) ∧ l = .established ∧ n = .established := by
  by_cases h : a.or j = .established
  · simp [inquiry, h, ← either_yes, FactStatus.and_eq_established_iff]
  · simp [inquiry, h, ← either_yes]

/-- 方式类别，分类对象是程序形式。 -/
@[legal_model, legal_non_action] inductive Form where
  | questionnaire | hearing | field | commissioned
  deriving DecidableEq

@[legal_model] def forms : LegalModel (List Form) :=
  ⟨{ source := .inEdition ⟨"cn_05_020", "2025-12-27"⟩ 42 "2"
       "书面问卷、召开听证会、实地调查、委托调查"
     methods := [.literal]
     conclusion := "列出四种明示程序形式。"
     scopeNote := "仅供识别明列方式，未列方式须另核。" },
   [.questionnaire, .hearing, .field, .commissioned]⟩

@[legal_model] def formTerms : LegalModel.EnumerationMapping forms :=
  { entries := [("书面问卷", [.questionnaire]), ("召开听证会", [.hearing]),
                ("实地调查", [.field]), ("委托调查", [.commissioned])] }

@[legal_model] def methodBasis : LegalModel ((Form → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_020", "2025-12-27"⟩ 42 "2"
       "调查可以采取书面问卷、召开听证会、实地调查、委托调查等方式进行。"
     methods := [.literal]
     conclusion := "四种方式任选其一即可找到明文依据，其他方式由外部核实。"
     scopeNote := "仅问有无至少一种有依据的方式，不为同时采用的其他方式背书。"
     externalFacts := ["每种方式是否采用，另有已采用且有依据的方式是否成立。"] },
   fun used other => forms.expected.foldr (fun f acc => (used f).or acc) other⟩

theorem methods_iff (u : Form → FactStatus) (o : FactStatus) :
    methodBasis.expected u o = .established ↔
      u .questionnaire = .established ∨ u .hearing = .established ∨
      u .field = .established ∨ u .commissioned = .established ∨ o = .established := by
  simp only [methodBasis, forms, List.foldr, either_yes]

example : methodBasis.expected (fun _ => .negated) .undetermined = .undetermined := rfl

/-- 对已启动且已有调查结果的案件，分别检查两次公告及结案文书。 -/
@[legal_model] def notices :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_020", "2025-12-27"⟩ 42 "3"
       "国务院对外贸易主管部门根据调查结果，提出调查报告或者作出处理裁定，并发布公告。"
     supporting := [⟨.inEdition ⟨"cn_05_020", "2025-12-27"⟩ 42 "1"
       "启动对外贸易调查，由国务院对外贸易主管部门发布公告。", .relatedProvision, "启动公告另查，不能由结案公告替代。"⟩]
     methods := [.literal]
     conclusion := "主管部门须在启动时公告，依结果提出报告或作出裁定并公告。"
     scopeNote := "只核对主管部门在两阶段的行为，调查其他程序另核。"
     externalFacts := ["启动公告、依结果提出报告或作出处理裁定、结案公告。"] },
   fun start report ruling finish => start.and ((report.or ruling).and finish)⟩

theorem notices_iff (s r d f : FactStatus) :
    notices.expected s r d f = .established ↔
      s = .established ∧ (r = .established ∨ d = .established) ∧ f = .established := by
  simp only [notices, FactStatus.and_eq_established_iff, either_yes]

/-! ## 三类进口救济。各损害输入均包含由该条所述进口事实造成的因果判断。 -/

/-- 前两项针对已建立的国内产业，第三项针对建立国内产业。每类措施独立取证。 -/
@[legal_model] structure MaterialEffects where
  injury : FactStatus
  threat : FactStatus
  obstruction : FactStatus

@[legal_model] def material (e : MaterialEffects) : FactStatus :=
  (e.injury.or e.threat).or e.obstruction

/-- 同一可比数量的出口价与正常价值，按统一币种以分计，不能精确比较时不填。 -/
@[legal_model] def belowNormal : Option (Nat × Nat) → FactStatus
  | none => .undetermined
  | some (price, normal) => .ofBool (decide (price < normal))

@[legal_model] def dumping :
    LegalModel (FactStatus → Option (Nat × Nat) → MaterialEffects → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_020", "2025-12-27"⟩ 45 "1"
       "其他国家或者地区的产品以低于正常价值的倾销方式进入我国市场，对已建立的国内产业造成实质损害或者产生实质损害威胁，或者对建立国内产业造成实质阻碍的，国家可以采取反倾销措施，消除或者减轻这种损害或者损害的威胁或者阻碍。"
     methods := [.literal]
     conclusion := "境外产品以倾销方式进入我国市场须低于正常价值，三类实质影响具备其一即可满足损害条件。"
     scopeNote := "仅查反倾销实体要件，不计算正常价值、税率或决定措施。"
     assumptions := ["比较对为同一口径的精确分值。缺证不以零补足。"]
     externalFacts := ["境外产品进入我国市场及价格以外的倾销事实、可比价格、各项实质影响及因果关系。"] },
   fun entry values effects => entry.and ((belowNormal values).and (material effects))⟩

theorem dumping_iff (i : FactStatus) (p n : Nat) (e : MaterialEffects) :
    dumping.expected i (some (p, n)) e = .established ↔
      i = .established ∧ p < n ∧
      ((e.injury = .established ∨ e.threat = .established) ∨ e.obstruction = .established) := by
  simp only [dumping, FactStatus.and_eq_established_iff, material, either_yes]
  by_cases h : p < n <;> simp [belowNormal, h, FactStatus.ofBool]

theorem normal_edges (n : Nat) (e : MaterialEffects) :
    dumping.expected .established (some (n, n+1)) e = material e ∧
    dumping.expected .established (some (n, n)) e = .negated ∧
    dumping.expected .established (some (n+1, n)) e = .negated := by
  simp [dumping, belowNormal, FactStatus.ofBool, FactStatus.established_and]
  rw [decide_eq_false (show ¬ n + 1 < n by omega)]
  exact ⟨rfl, rfl⟩

theorem price_missing (i : FactStatus) (e : MaterialEffects) :
    dumping.expected i none e =
      if i = .negated ∨ material e = .negated then .negated else .undetermined := by
  change i.and (FactStatus.undetermined.and (material e)) = _
  cases i <;> cases material e <;> decide

@[legal_model] def countervailing :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → MaterialEffects → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_020", "2025-12-27"⟩ 47 "1"
       "进口的产品直接或者间接地接受出口国家或者地区给予的任何形式的专向性补贴，对已建立的国内产业造成实质损害或者产生实质损害威胁，或者对建立国内产业造成实质阻碍的，国家可以采取反补贴措施，消除或者减轻这种损害或者损害的威胁或者阻碍。"
     methods := [.literal]
     conclusion := "进口产品直接或间接受出口国或地区给予的补贴均可，但须具有专向性且造成相应实质影响。"
     scopeNote := "仅核反补贴实体要件，未要求低价或进口激增。"
     externalFacts := ["产品进口、直接和间接受出口国或地区补贴、专向性、本项补贴进口所致影响。"] },
   fun imported direct indirect specific e =>
     imported.and ((direct.or indirect).and (specific.and (material e)))⟩

theorem subsidy_iff (i d r s : FactStatus) (e : MaterialEffects) :
    countervailing.expected i d r s e = .established ↔
      i = .established ∧ (d = .established ∨ r = .established) ∧ s = .established ∧
      ((e.injury = .established ∨ e.threat = .established) ∨ e.obstruction = .established) := by
  simp only [countervailing, material, FactStatus.and_eq_established_iff, either_yes]

theorem indirect_obstruction (s : FactStatus) :
    countervailing.expected .established .negated .established s
      ⟨.negated, .negated, .established⟩ = s := by cases s <;> rfl

@[legal_model] def safeguard :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_020", "2025-12-27"⟩ 48 "1"
       "因进口产品数量大量增加，对生产同类产品或者与其直接竞争的产品的国内产业造成严重损害或者严重损害威胁的，国家可以采取必要的保障措施，消除或者减轻这种损害或者损害的威胁，并可以对该产业提供必要的支持。"
     methods := [.literal]
     conclusion := "进口数量大量增加须对生产同类或直接竞争产品的国内产业造成严重损害或严重损害威胁。"
     scopeNote := "仅查保障措施实体门槛，不决定具体措施的必要性或产业支持。"
     externalFacts := ["数量大量增加、国内产业产品同类或直接竞争、由此造成的严重损害和威胁。"] },
   fun surge like competing serious threat =>
     surge.and ((like.or competing).and (serious.or threat))⟩

theorem safeguard_iff (q l c s t : FactStatus) :
    safeguard.expected q l c s t = .established ↔
      q = .established ∧ (l = .established ∨ c = .established) ∧
      (s = .established ∨ t = .established) := by
  simp only [safeguard, FactStatus.and_eq_established_iff, either_yes]

theorem obstruction_not_serious_injury (n : Nat) (q l c : FactStatus) :
    dumping.expected .established (some (n, n+1)) ⟨.negated, .negated, .established⟩ =
      .established ∧ safeguard.expected q l c .negated .negated = .negated := by
  rw [(normal_edges n _).1]
  cases q <;> cases l <;> cases c <;> decide

-- 2025 年修订后按各判断的主法源、辅引顺序核对条号，防止旧条号或相邻条号混入。
example :
    [goodsGround.reading, serviceGround.reading, automatic.reading, filing.reading,
     management.reading, technology.reading, permission.reading, inquiry.reading,
     forms.reading, methodBasis.reading, notices.reading, dumping.reading,
     countervailing.reading, safeguard.reading].map
       (fun r => r.source.provision.article :: r.supporting.map (·.source.provision.article)) =
    [[18, 18, 18], [29, 29, 29], [17, 17], [17, 21], [21], [21, 17], [21, 21, 21],
     [41, 41], [42], [42], [42, 42], [45], [47], [48]] := rfl

end CnLaw.Semantics.Economic.ForeignTrade.ControlsAndRemedies
