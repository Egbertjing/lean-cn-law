import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国国家通用语言文字法》分领域用语用字要求
2025-12-27 修订，2026-01-01 施行。第10至14、17、21条节选。
https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=104475

先核公务例外与教学范围，再区分出版、播音、公共标示的外文条件，
最后核对数字载体和人员要求。每次核同一对象、同一用途或同一岗位。
三值否定仅否定所问要件。证据冲突按未定输入，不据此评价整体合法性或处罚。
-/

namespace CnLaw.Semantics.CommonLanguage.SectorStandards
open CnLaw CnLaw.Organization

@[legal_auxiliary "将逐项事实按三值析取汇总，不设定任何类别或法律效果"]
private def anyFact {α : Type} (xs : List α) (f : α → FactStatus) : FactStatus :=
  xs.foldr (fun x acc => (f x).or acc) .negated

@[legal_auxiliary "三值析取成立的通用分解，用于逐项核对"]
private theorem or_yes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 第一项核公务场景，第二项核能否直接依一般规定要求使用国家通用语言文字。 -/
@[legal_model] def official :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_036", "2026-01-01", 10, "1"⟩,
        "国家机关以国家通用语言文字为公务用语用字。法律另有规定的除外。"⟩
     methods := [.literal]
     conclusion := "国家机关公务须排查法律另有规定。确认另有规定时转查该法。"
     scopeNote := "主体或用途不符时不作个案结论。未查明其他法律时不推定一般规则适用。"
     externalFacts := ["国家机关身份、公务性质、是否有适用于该事项的法律特别规定。"] },
   fun organ business special =>
     let within := organ.and business
     (within, if within = .established then special.not else .undetermined)⟩

theorem official_default (o b s : FactStatus) :
    (official.expected o b s).2 = .established ↔
      o = .established ∧ b = .established ∧ s = .negated := by
  cases o <;> cases b <;> cases s <;> decide

theorem official_defer (o b s : FactStatus) :
    (official.expected o b s).2 = .undetermined ↔
      o ≠ .established ∨ b ≠ .established ∨ s = .undetermined := by
  cases o <;> cases b <;> cases s <;> decide

/-- 学校和其他教育机构均受基本教学用语用字要求约束。 -/
@[legal_model, legal_non_action] inductive School where
  | school | other
  deriving DecidableEq

@[legal_model] def schoolScope : LegalModel (List School) :=
  ⟨{ source := ⟨⟨.registered "cn_02_036", "2026-01-01", 11, "1"⟩,
        "学校及其他教育机构以国家通用语言文字为基本的教育教学用语用字。"⟩
     methods := [.literal]
     conclusion := "学校和其他教育机构均受基本教学用语用字要求约束。"
     scopeNote := "按同一对象核定各类别，列入范围不单独证明其他要件。" },
   [.school, .other]⟩

@[legal_model] def schoolTerms : LegalModel.EnumerationMapping schoolScope where
  entries := [("学校", [.school]), ("其他教育机构", [.other])]

@[legal_model] def schoolBookScope : LegalModel (List School) :=
  ⟨{ source := ⟨⟨.registered "cn_02_036", "2026-01-01", 11, "2"⟩,
        "学校及其他教育机构使用的教材，应当符合国家通用语言文字的规范和标准。"⟩
     methods := [.literal]
     conclusion := "教材规范适用于学校和其他教育机构使用的教材。"
     scopeNote := "按同一对象核定各类别，列入范围不单独证明其他要件。" },
   [.school, .other]⟩

@[legal_model] def schoolBookTerms : LegalModel.EnumerationMapping schoolBookScope where
  entries := [("学校", [.school]), ("其他教育机构", [.other])]

/-- 同一机构的基本教育教学用语用字要求与所用教材的规范、标准要求。 -/
@[legal_model] def teaching :
    LegalModel ((School → FactStatus) → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := schoolScope.reading.source
     supporting := [⟨schoolBookScope.reading.source, .relatedProvision, "第2款首句另核教材。"⟩]
     methods := [.literal]
     conclusion := "教育教学活动与使用教材分别核定，前者不以使用教材为条件。"
     scopeNote := "基本用语不推导排他使用。统编教材的使用及受教育者能力另核。"
     externalFacts := ["机构类别、是否为教育教学活动、是否为该机构所用教材。"] },
   fun institution instruction book =>
     ((anyFact schoolScope.expected institution).and instruction,
      (anyFact schoolBookScope.expected institution).and book)⟩

theorem teaching_scope (f : School → FactStatus) (i b : FactStatus) :
    (teaching.expected f i b).1 = .established ↔
      (f .school = .established ∨ f .other = .established) ∧ i = .established := by
  simp [teaching, anyFact, schoolScope, FactStatus.and_eq_established_iff, or_yes]

theorem textbook_scope (f : School → FactStatus) (i b : FactStatus) :
    (teaching.expected f i b).2 = .established ↔
      (f .school = .established ∨ f .other = .established) ∧ b = .established := by
  simp [teaching, anyFact, schoolBookScope, FactStatus.and_eq_established_iff, or_yes]

/-- 中文出版物的一般规范要求与必要注释义务。 -/
@[legal_model] def publication :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_036", "2026-01-01", 12, "2"⟩,
        "中文出版物中需要使用外国语言文字的，应当用国家通用语言文字作必要的注释。"⟩
     supporting := [⟨⟨⟨.registered "cn_02_036", "2026-01-01", 12, "1"⟩,
        "中文出版物应当符合国家通用语言文字的规范和标准。"⟩, .relatedProvision, "一般规范要求独立存在。"⟩]
     methods := [.literal]
     conclusion := "中文出版物须合规范和标准，需要使用外国语言文字时另须用国家通用语言文字作必要注释。"
     scopeNote := "不判注释是否充分，不将出现外文等同于需要使用。"
     externalFacts := ["中文出版物属性、使用外国语言文字的需要。"] },
   fun chinese need => (chinese, chinese.and need)⟩

theorem annotation_trigger (c n : FactStatus) :
    (publication.expected c n).2 = .established ↔ c = .established ∧ n = .established :=
  FactStatus.and_eq_established_iff c n

theorem publication_independent (n : FactStatus) :
    publication.expected .established n = (.established, n) := by cases n <;> rfl

/-- 广播电台和电视台均以普通话为基本播音用语。 -/
@[legal_model, legal_non_action] inductive Station where
  | radio | tv
  deriving DecidableEq

@[legal_model] def stationScope : LegalModel (List Station) :=
  ⟨{ source := ⟨⟨.registered "cn_02_036", "2026-01-01", 13, "1"⟩,
        "广播电台、电视台以普通话为基本的播音用语。"⟩
     methods := [.literal]
     conclusion := "广播电台和电视台均以普通话为基本播音用语。"
     scopeNote := "按同一对象核定各类别，列入范围不单独证明其他要件。" },
   [.radio, .tv]⟩

@[legal_model] def stationTerms : LegalModel.EnumerationMapping stationScope where
  entries := [("广播电台", [.radio]), ("电视台", [.tv])]

/-- 基本播音规则、外语审批要求及该项审批尚缺的事实。 -/
@[legal_model] def broadcast :
    LegalModel ((Station → FactStatus) → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_036", "2026-01-01", 13, "2"⟩,
        "需要使用外国语言为播音用语的，须经国务院广播电视主管部门批准。"⟩
     supporting := [⟨stationScope.reading.source, .relatedProvision, "承接上一款的播音主体。"⟩]
     methods := [.literal, .systematic]
     conclusion := "需要外语播音的电台或电视台须经国务院广播电视主管部门批准。"
     scopeNote := "仅核本次播音。地方批准不能代替该批准，不由此判断方言许可。"
     externalFacts := ["台站类别、外语播音需要、国务院广播电视主管部门对本次外语播音的批准。"] },
   fun station need approved =>
     let basic := anyFact stationScope.expected station
     let required := basic.and need
     (basic, required, required.and approved.not)⟩

theorem approval_required (f : Station → FactStatus) (n a : FactStatus) :
    (broadcast.expected f n a).2.1 = .established ↔
      (f .radio = .established ∨ f .tv = .established) ∧ n = .established := by
  simp [broadcast, anyFact, stationScope, FactStatus.and_eq_established_iff, or_yes]

theorem approval_missing (f : Station → FactStatus) (n a : FactStatus) :
    (broadcast.expected f n a).2.2 = .established ↔
      (broadcast.expected f n a).2.1 = .established ∧ a = .negated := by
  change FactStatus.and _ a.not = .established ↔ _
  rw [FactStatus.and_eq_established_iff]
  cases a <;> simp [FactStatus.not] <;> rfl

example : broadcast.expected (fun | .radio => .established | .tv => .negated)
    .established .undetermined = (.established, .established, .undetermined) := by decide

/-- 四类标示逐项核实，“等”只接纳另经核实的同类标示。 -/
@[legal_model, legal_non_action] inductive Display where
  | sign | advertisement | notice | board | similar
  deriving DecidableEq

@[legal_model] def displayScope : LegalModel (List Display) :=
  ⟨{ source := ⟨⟨.registered "cn_02_036", "2026-01-01", 14, "1"⟩,
        "因公共服务需要，招牌、广告、告示、标志牌等使用外国文字并同时使用中文的，应当使用规范汉字，并以规范汉字为主。"⟩
     methods := [.literal]
     conclusion := "四类标示逐项核实，“等”只接纳另经核实的同类标示。"
     scopeNote := "按同一对象核定各类别，列入范围不单独证明其他要件。" },
   [.sign, .advertisement, .notice, .board, .similar]⟩

@[legal_model] def displayTerms : LegalModel.EnumerationMapping displayScope where
  entries := [("招牌", [.sign]), ("广告", [.advertisement]), ("告示", [.notice]), ("标志牌", [.board]), ("等", [.similar])]

/-- 仅核并用时使用规范汉字并以之为主的双重要求。 -/
@[legal_model] def prominentChinese :
    LegalModel ((Display → FactStatus) → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := displayScope.reading.source
     methods := [.literal]
     conclusion := "因公共服务需要，在所列或同类标示同时用外国文字和中文，两项要求共同触发。"
     scopeNote := "不据此推断仅用外国文字合法，不设字号比例。"
     externalFacts := ["标示类别、公共服务需要、同一标示同一时点的外国文字及中文使用情况。"] },
   fun display need foreign chinese =>
     (anyFact displayScope.expected display).and (need.and (foreign.and chinese))⟩

theorem prominence_trigger (f : Display → FactStatus) (n x c : FactStatus) :
    prominentChinese.expected f n x c = .established ↔
      (f .sign = .established ∨ f .advertisement = .established ∨ f .notice = .established ∨
       f .board = .established ∨ f .similar = .established) ∧
      n = .established ∧ x = .established ∧ c = .established := by
  simp [prominentChinese, anyFact, displayScope, FactStatus.and_eq_established_iff, or_yes]

theorem concurrent_text (f : Display → FactStatus) (h : f .sign = .established) (c : FactStatus) :
    prominentChinese.expected f .established .established c = c := by
  simp only [prominentChinese, anyFact, displayScope, List.foldr, h, FactStatus.established_and]
  cases c <;> rfl

/-- 输入同一标示使用规范汉字的事实及其主次。只在并用条款适用时评价这两项。 -/
@[legal_model] def displayCompliance :
    LegalModel ((Display → FactStatus) → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := displayScope.reading.source
     methods := [.literal]
     conclusion := "使用规范汉字且以之为主才满足双重要求。未使用却称以之为主时须复核。"
     scopeNote := "适用条件未成立或事实矛盾时不作合规判断。只核本句，不处理手书字许可。"
     externalFacts := ["并用条件、是否使用规范汉字、是否以规范汉字为主。"] },
   fun f n x c standard primary =>
     if prominentChinese.expected f n x c = .established then
       if standard = .negated ∧ primary = .established then .undetermined
       else standard.and primary
     else .undetermined⟩

theorem prominence_matters (f : Display → FactStatus) (n x c : FactStatus)
    (h : prominentChinese.expected f n x c = .established) (primary : FactStatus) :
    displayCompliance.expected f n x c .established primary = primary ∧
    displayCompliance.expected f n x c .negated .established = .undetermined := by
  simp [displayCompliance, h, FactStatus.established_and]

theorem display_defer (f : Display → FactStatus) (n x c a b : FactStatus)
    (h : prominentChinese.expected f n x c ≠ .established) :
    displayCompliance.expected f n x c a b = .undetermined := by
  simp [displayCompliance, h]

example : displayCompliance.expected (fun | .advertisement => .established | _ => .negated)
    .established .established .established .established .negated = .negated := by decide

/-- 产品单列，门户网站、移动应用程序及经核定的其他同类互联网信息平台另查主办或服务性质。 -/
@[legal_model, legal_non_action] inductive Medium where
  | product | portal | app | similar
  deriving DecidableEq

@[legal_model] def mediumScope : LegalModel (List Medium) :=
  ⟨{ source := ⟨⟨.registered "cn_02_036", "2026-01-01", 17, "1"⟩,
        "信息处理和信息技术产品以及政府主办的或者提供社会公共服务的门户网站、移动应用程序等互联网信息平台中使用的国家通用语言文字，应当符合国家的规范和标准。"⟩
     methods := [.literal]
     conclusion := "产品单列，门户网站、移动应用程序及经核定的其他同类互联网信息平台另查主办或服务性质。"
     scopeNote := "按同一对象核定各类别，列入范围不单独证明其他要件。" },
   [.product, .portal, .app, .similar]⟩

@[legal_model] def mediumTerms : LegalModel.EnumerationMapping mediumScope where
  entries := [("信息处理和信息技术产品", [.product]), ("门户网站", [.portal]), ("移动应用程序", [.app]), ("等互联网信息平台", [.similar])]

/-- 产品与平台可重叠。分别返回载体条件与其中已用国家通用语言文字的规范要求。 -/
@[legal_model] def digital :
    LegalModel ((Medium → FactStatus) → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := mediumScope.reading.source
     methods := [.literal]
     conclusion := "主办或服务限定只修饰平台。产品独立适用，实际使用的国家通用语言文字须合国家规范和标准。"
     scopeNote := "产品按原文合并核定，不从载体属性推出必须使用。"
     externalFacts := ["载体类别、政府主办、提供社会公共服务、其中实际使用国家通用语言文字。"] },
   fun medium govt service used =>
     let covered := anyFact mediumScope.expected fun
       | .product => medium .product
       | m => (medium m).and (govt.or service)
     (covered, covered.and used)⟩

theorem digital_trigger (f : Medium → FactStatus) (g s u : FactStatus) :
    (digital.expected f g s u).2 = .established ↔
      (f .product = .established ∨
       ((f .portal = .established ∨ f .app = .established ∨ f .similar = .established) ∧
         (g = .established ∨ s = .established))) ∧ u = .established := by
  simp [digital, anyFact, mediumScope, FactStatus.and_eq_established_iff, or_yes, or_and_right]

theorem product_independent (f : Medium → FactStatus) (h : f .product = .established)
    (g s u : FactStatus) : digital.expected f g s u = (.established, u) := by
  simp only [digital, anyFact, mediumScope, List.foldr, h]
  cases u <;> rfl

/-- 只核平台路径。非政府主办时，公共服务事实缺证不能按否定处理。 -/
theorem app_service (s : FactStatus) :
    digital.expected (fun | .app => .established | _ => .negated) .negated s .established =
      (s, s) := by cases s <;> decide

example : digital.expected (fun | .portal => .established | _ => .negated)
    .established .negated .negated = (.established, .negated) := by decide

/-- 逐一核定第2款明列人员，按所查身份对应的国家等级标准判断。 -/
@[legal_model, legal_non_action] inductive Role where
  | announcer | host | actor | teacher | officialStaff
  deriving DecidableEq

@[legal_model] def roleScope : LegalModel (List Role) :=
  ⟨{ source := ⟨⟨.registered "cn_02_036", "2026-01-01", 21, "2"⟩,
        "播音员、节目主持人、影视话剧演员、教师、国家机关工作人员的普通话水平应当达到国家规定的普通话等级标准；对尚未达到国家规定的普通话等级标准的，区分情况进行培训。"⟩
     methods := [.literal]
     conclusion := "逐一核定第2款明列人员，按所查身份对应的国家等级标准判断。"
     scopeNote := "按同一对象核定各类别，列入范围不单独证明其他要件。" },
   [.announcer, .host, .actor, .teacher, .officialStaff]⟩

@[legal_model] def roleTerms : LegalModel.EnumerationMapping roleScope where
  entries := [("播音员", [.announcer]), ("节目主持人", [.host]), ("影视话剧演员", [.actor]), ("教师", [.teacher]), ("国家机关工作人员", [.officialStaff])]

/-- 岗位说普通话能力要求、法定人员等级要求及区分情况培训条件。 -/
@[legal_model] def proficiency :
    LegalModel ((Role → FactStatus) → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := roleScope.reading.source
     supporting := [⟨⟨⟨.registered "cn_02_036", "2026-01-01", 21, "1"⟩,
        "以普通话作为工作语言的岗位，其工作人员应当具备说普通话的能力。"⟩, .relatedProvision, "岗位能力要求另有触发条件。"⟩]
     methods := [.literal]
     conclusion := "第2款不另要求证明岗位工作语言。该款人员尚未达标时区分情况培训。"
     scopeNote := "每次就一个岗位身份核定，不统一设定等级，不决定培训方式或第3款行业标准。"
     externalFacts := ["人员身份、所在岗位是否以普通话为工作语言、是否达到相应国家普通话等级标准。"] },
   fun role workingLanguage meets =>
     let listed := anyFact roleScope.expected role
     (workingLanguage, listed, listed.and meets.not)⟩

theorem training_scope (f : Role → FactStatus) (w m : FactStatus) :
    (proficiency.expected f w m).2.2 = .established ↔
      (f .announcer = .established ∨ f .host = .established ∨ f .actor = .established ∨
       f .teacher = .established ∨ f .officialStaff = .established) ∧ m = .negated := by
  cases m <;> simp [proficiency, anyFact, roleScope, FactStatus.and_eq_established_iff,
    or_yes, FactStatus.not]

theorem teacher_grade_unknown (w : FactStatus) :
    proficiency.expected (fun | .teacher => .established | _ => .negated) w .undetermined =
      (w, .established, .undetermined) := by cases w <;> decide

theorem ability_without_listed_role (m : FactStatus) :
    proficiency.expected (fun _ => .negated) .established m =
      (.established, .negated, .negated) := by cases m <;> decide

/-- 按独立核对的条款顺序检查主引及辅引，防止规则计算未变而法源错位。 -/
example :
    let readings := [official.reading, teaching.reading, publication.reading, broadcast.reading,
      prominentChinese.reading, digital.reading, proficiency.reading]
    (readings.flatMap fun r => r.source :: r.supporting.map (·.source)).map
      (fun s => (s.provision.article, s.provision.paragraph)) =
      [(10, "1"), (11, "1"), (11, "2"), (12, "2"), (12, "1"), (13, "2"), (13, "1"),
       (14, "1"), (17, "1"), (21, "2"), (21, "1")] := by decide

end CnLaw.Semantics.CommonLanguage.SectorStandards
