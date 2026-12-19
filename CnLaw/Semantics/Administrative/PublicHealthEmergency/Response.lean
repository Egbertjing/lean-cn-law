import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国突发公共卫生事件应对法》应急响应与权益保障
2025-09-12 通过，2025-11-01 施行。国家市场监督管理总局刊载全文
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2026/art_e8dee9361eaa4d83a63f0c603dbf2df1.html

第36、38、39条启动与预案，第9、39、40条措施选择和公告，第46条保障，
第49条调整与解除，第8条信息删除，末尾用第2条检查特别规定。按同一事件逐环节核实，主体资格包含管辖。
三值结论只回答所列条件是否成立。缺证或证据冲突的事实填未定。立即、及时由外部核定。
-/

namespace CnLaw.Semantics.PublicHealthEmergency.Response
open CnLaw CnLaw.Organization

/-- 第36条第2款。区分风险消除后的预警解除和事件发生后的立即响应。
两项输入分别针对同一预警所指的同一风险、同一时点，矛盾记录不选边。 -/
@[legal_model] def warning :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_081", "2025-09-12", 36, "2"⟩,
       "县级以上人民政府应当根据事态发展，适时调整预警措施；发生突发公共卫生事件的风险消除后，应当及时宣布解除预警，并解除已经采取的预警措施；发生突发公共卫生事件的，应当立即启动应急响应。"⟩
     methods := [.literal]
     conclusion := "风险消除触发宣布解除预警和解除预警措施，事件发生触发立即启动响应。"
     scopeNote := "限已发布预警的县级以上人民政府。依次输出两组义务的触发条件。"
     assumptions := ["同一风险既确认已消除又确认已实现时先查证，另次风险另算。"]
     externalFacts := ["主体资格、发生风险是否消除、事件是否发生。"] },
   fun government gone occurred =>
     if government ≠ .established ∨ (gone = .established ∧ occurred = .established)
     then (.undetermined, .undetermined) else (gone, occurred)⟩

theorem warning_routes (g r e : FactStatus) :
    (warning.expected g r e).2 = .established ↔
      g = .established ∧ r ≠ .established ∧ e = .established := by
  cases g <;> cases r <;> cases e <;> decide

example : warning.expected .established .established .established =
    (.undetermined, .undetermined) ∧
    warning.expected .established .established .negated = (.established, .negated) := by decide

/-- 第38条政府环节。越级是可选路径，单列其必要性条件。 -/
@[legal_model] structure Launch where
  government : FactStatus -- 接受本级部门报告的人民政府
  decision : FactStatus -- 立即决定启动
  publicNotice : FactStatus -- 向社会发布公告
  nextLevel : FactStatus -- 同时报告上一级政府
  peers : FactStatus -- 已履行可能受影响地区的同级政府通报要求
  necessary : FactStatus -- 越级上报的必要性

@[legal_model] def launch : LegalModel (Launch → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_081", "2025-09-12", 38, "1"⟩,
       "人民政府应当立即决定启动应急响应、向社会发布公告，同时报告上一级人民政府，必要时可以越级上报，并通报可能受到影响地区的同级人民政府。"⟩
     methods := [.literal]
     conclusion := "决定、公告、同时报告和通报是并列要求，必要时可越级不取消上一级报告。"
     scopeNote := "第一项核对政府必办事项，第二项仅查越级许可条件。无上一级的情形另核。"
     externalFacts := ["本级受报政府身份和层级关系、各项履行及越级必要性。"] },
   fun f => if f.government = .established then
     (FactStatus.all [f.decision, f.publicNotice, f.nextLevel, f.peers], f.necessary)
     else (.undetermined, .undetermined)⟩

theorem launch_iff (f : Launch) :
    (launch.expected f).1 = .established ↔
      f.government = .established ∧ f.decision = .established ∧
      f.publicNotice = .established ∧ f.nextLevel = .established ∧ f.peers = .established := by
  by_cases h : f.government = .established <;>
    simp [launch, h, FactStatus.all, FactStatus.and_eq_established_iff]

theorem leapfrog_no_substitute (d a p : FactStatus) :
    launch.expected ⟨.established, d, a, .negated, p, .established⟩ =
      (.negated, .established) := by
  cases d <;> cases a <;> cases p <;> decide

/-- 启动后的预案执行。启动义务成立本身不能证明响应已启动。 -/
@[legal_model] def plan :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_081", "2025-09-12", 39, "1"⟩,
       "县级以上人民政府启动应急响应，应当组织有关部门按照突发公共卫生事件应急预案进行处置。"⟩
     methods := [.literal]
     conclusion := "实际启动后，须组织有关部门，且处置须遵循应急预案。"
     scopeNote := "只检查已启动响应的县级以上人民政府，尚未启动时不评价履行。"
     externalFacts := ["县级以上政府资格、实际启动、组织有关部门和按预案处置。"] },
   fun g started organized followed =>
     if g.and started = .established then organized.and followed else .undetermined⟩

theorem plan_iff (g s o f : FactStatus) :
    plan.expected g s o f = .established ↔
      g = .established ∧ s = .established ∧ o = .established ∧ f = .established := by
  cases g <;> cases s <;> cases o <;> cases f <;> decide

theorem duty_before_launch (o f : FactStatus) :
    (warning.expected .established .negated .established).2 = .established ∧
    plan.expected .established .undetermined o f = .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 第9条。按一个拟选方案，分别核对基础要求与有多个方案时的选择要求。 -/
@[legal_model] structure Choice where
  authority : FactStatus -- 法定权限
  procedure : FactStatus -- 法定程序
  fit : FactStatus -- 与事件性质和可能危害的程度、范围等相适应
  alternatives : FactStatus -- 有多种措施可供选择
  protection : FactStatus -- 有利于最大程度保护单位和个人合法权益
  lessHarm : FactStatus -- 对他人权益损害较小
  lessImpact : FactStatus -- 对生产生活影响较小

@[legal_model] def selection : LegalModel (Choice → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_081", "2025-09-12", 9, "1"⟩,
       "采取突发公共卫生事件应对措施，应当依照法定权限和程序，与突发公共卫生事件的性质和可能造成危害的程度、范围等相适应；有多种措施可供选择的，应当选择有利于最大程度保护单位和个人合法权益，且对他人权益损害和生产生活影响较小的措施，并根据情况变化及时调整。"⟩
     methods := [.literal]
     conclusion := "权限、程序和相适应始终要查。多个方案还须兼顾最大保护、较小损害与较小影响。"
     scopeNote := "仅检查选择时的要求，后续情况变化另查。未满足不推断措施效力。"
     externalFacts := ["可选方案及各项评价分别查明，不以损害较小推定相适应。"] },
   fun f => FactStatus.all [f.authority, f.procedure, f.fit,
     f.alternatives.not.or (FactStatus.all [f.protection, f.lessHarm, f.lessImpact])]⟩

theorem selection_iff (f : Choice) :
    selection.expected f = .established ↔
      f.authority = .established ∧ f.procedure = .established ∧ f.fit = .established ∧
      (f.alternatives = .negated ∨
        f.protection = .established ∧ f.lessHarm = .established ∧ f.lessImpact = .established) := by
  have cond (a b : FactStatus) :
      a.not.or b = .established ↔ a = .negated ∨ b = .established := by
    cases a <;> cases b <;> decide
  simp [selection, FactStatus.all, FactStatus.and_eq_established_iff, cond]

theorem alternatives_unknown (p i : FactStatus) :
    selection.expected ⟨.established, .established, .established, .undetermined,
      p, .negated, i⟩ = .undetermined := by
  cases p <;> cases i <;> decide

/-- 第39条第1款第4、6项的措施。仅表示这两项，不封闭全条。 -/
@[legal_model, legal_action] inductive Measure where
  | screening | monitoring | observation | prophylaxis -- 排查、监测、医学观察、预防性服药
  | work | business | classes -- 停工、停业、停课
  deriving DecidableEq

@[legal_model] def health : LegalModel (List Measure) :=
  ⟨{ source := ⟨⟨.registered "cn_04_081", "2025-09-12", 39, "1.4"⟩,
       "（四）实施人员排查、健康监测、医学观察、预防性服药；"⟩
     methods := [.literal]
     conclusion := "分别识别第四项中的四种措施。"
     scopeNote := "医学观察未在本项限定为仅适用于密切接触者。" },
   [.screening, .monitoring, .observation, .prophylaxis]⟩

@[legal_model] def healthMap : LegalModel.EnumerationMapping health :=
  { entries := [("实施人员排查", [.screening]), ("健康监测", [.monitoring]),
      ("医学观察", [.observation]), ("预防性服药", [.prophylaxis])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def suspensions : LegalModel (List Measure) :=
  ⟨{ source := ⟨⟨.registered "cn_04_081", "2025-09-12", 39, "1.6"⟩,
       "（六）停工、停业、停课；"⟩
     methods := [.literal]
     conclusion := "第六项并列三类停止措施。"
     scopeNote := "仅表明措施类别，不由列名推定有权限。" },
   [.work, .business, .classes]⟩

@[legal_model] def suspensionMap : LegalModel.EnumerationMapping suspensions :=
  { entries := [("停工", [.work]), ("停业", [.business]), ("停课", [.classes])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 选择一项措施时，合查主体、处置范围、明列依据与第9条要求。 -/
@[legal_model] def measureCheck :
    LegalModel (FactStatus → FactStatus → Measure → Choice → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_081", "2025-09-12", 39, "1"⟩,
       "县级以上人民政府处置突发公共卫生事件，可以在一定范围内采取下列一项或者多项应急处置措施："⟩
     methods := [.literal, .systematic]
     supporting := [⟨health.reading.source, .relatedProvision, "第四项措施。"⟩,
       ⟨suspensions.reading.source, .relatedProvision, "第六项措施。"⟩,
       ⟨selection.reading.source, .relatedProvision, "选择时的共同要求。"⟩]
     conclusion := "可以单选。即使列名，仍须在一定范围内并满足第九条。"
     scopeNote := "只核查处置中的县级以上政府拟选第四或第六项措施，不判断其他措施或特别法。"
     externalFacts := ["主体资格、处置范围及选择事实。"] },
   fun g withinScope m f =>
     if g = .established ∧ (m ∈ health.expected ∨ m ∈ suspensions.expected)
     then withinScope.and (selection.expected f) else .undetermined⟩

example (m : Measure) (f : Choice) (scope : FactStatus) :
    measureCheck.expected .negated scope m f = .undetermined := by
  simp [measureCheck]

theorem listed_not_enough (m : Measure) (a p h i : FactStatus) :
    measureCheck.expected .established .established m
      ⟨a, p, .negated, .negated, h, .established, i⟩ = .negated := by
  cases m <;> cases a <;> cases p <;> rfl

example : measureCheck.expected .established .established .observation
    ⟨.established, .established, .established, .negated,
      .undetermined, .undetermined, .undetermined⟩ = .established := by decide

/-- 第40条第2款。就采取措施的公告核对内容、范围、解释和期限。 -/
@[legal_model] structure Notice where
  issued : FactStatus -- 已公告
  content : FactStatus -- 具体内容明确
  extent : FactStatus -- 实施范围明确
  explained : FactStatus -- 已作必要解释说明
  determinable : FactStatus -- 当时可确定实施期限
  simultaneous : FactStatus -- 同时公告实施期限

@[legal_model] def notice : LegalModel (FactStatus → Notice → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_081", "2025-09-12", 40, "2"⟩,
       "县级以上人民政府采取应急处置措施，应当发布公告，明确措施的具体内容和实施范围，并进行必要的解释说明；可以确定措施实施期限的，应当同时公告实施期限；解除措施的，应当发布公告。"⟩
     methods := [.literal]
     conclusion := "采取措施时的公告、内容、范围、解释均必查。可确定期限才要求同时公告期限。"
     scopeNote := "限已采取措施的县级以上政府。不含解除措施公告。"
     assumptions := ["否认公告却确认同时公告期限时保留未定。"]
     externalFacts := ["主体、公告事实、期限可确定性及是否同步公告期限。"] },
   fun g f => if g = .established ∧ ¬(f.issued = .negated ∧ f.simultaneous = .established) then
     FactStatus.all [f.issued, f.content, f.extent, f.explained,
       f.determinable.not.or f.simultaneous] else .undetermined⟩

example : notice.expected .established
    ⟨.negated, .established, .established, .established, .established, .established⟩ =
      .undetermined := by decide

theorem notice_iff (g : FactStatus) (f : Notice) :
    notice.expected g f = .established ↔
      g = .established ∧ f.issued = .established ∧ f.content = .established ∧
      f.extent = .established ∧ f.explained = .established ∧
      (f.determinable = .negated ∨ f.simultaneous = .established) := by
  have cond (a b : FactStatus) :
      a.not.or b = .established ↔ a = .negated ∨ b = .established := by
    cases a <;> cases b <;> decide
  simp only [notice]
  split
  · rename_i h
    simp [h.1, FactStatus.all, FactStatus.and_eq_established_iff, cond]
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun k => h ⟨k.1, fun bad => by have := bad.1; rw [k.2.1] at this; contradiction⟩

theorem missing_duration (d : FactStatus) :
    notice.expected .established
      ⟨.established, .established, .established, .established, d, .negated⟩ = d.not := by
  cases d <;> decide

/-- 第46条第1款。只检查基本生活必需品供应与基本医疗服务两项。 -/
@[legal_model] def basicCare :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_081", "2025-09-12", 46, "1"⟩,
       "突发公共卫生事件应急处置期间，县级以上地方人民政府应当采取措施维持社会基本运行，保障食品、饮用水等基本生活必需品的供应，提供基本医疗服务"⟩
     methods := [.literal]
     conclusion := "应急处置期间，保障必需品供应与提供基本医疗服务都要履行。"
     scopeNote := "仅评价县级以上地方人民政府在处置期间的两项履行情况，特殊照顾另核。"
     externalFacts := ["政府层级及地方属性、是否处于处置期间、供应与医疗服务事实。"] },
   fun localGov during supplies care =>
     if localGov.and during = .established then supplies.and care else .undetermined⟩

theorem care_iff (g d s c : FactStatus) :
    basicCare.expected g d s c = .established ↔
      g = .established ∧ d = .established ∧ s = .established ∧ c = .established := by
  cases g <;> cases d <;> cases s <;> cases c <;> decide

@[legal_model] def wageMeasures : LegalModel (List Measure) :=
  ⟨{ source := ⟨⟨.registered "cn_04_081", "2025-09-12", 46, "3"⟩,
       "停工、停业"⟩
     methods := [.literal]
     conclusion := "工资与生活费条款只点名停工、停业。"
     scopeNote := "不把第三十九条的停课补入。" },
   [.work, .business]⟩

@[legal_model] def wageMap : LegalModel.EnumerationMapping wageMeasures :=
  { entries := [("停工", [.work]), ("停业", [.business])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def actions : LegalModel (Measure → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := health.reading.source
     supporting := [⟨suspensions.reading.source, .relatedProvision, "停止类措施。"⟩,
       ⟨wageMeasures.reading.source, .relatedProvision, "其中两类涉及劳动保障。"⟩]
     methods := [.systematic]
     conclusion := "均属采取措施，第四项明示实施。具体对象和动作仍按各项区分。"
     scopeNote := "抽象动作不授予权限。" },
   fun m => if m ∈ health.expected then [.takeMeasure, .implement] else [.takeMeasure]⟩

example : actions.expected .observation = [.takeMeasure, .implement] ∧
    actions.expected .classes = [.takeMeasure] := by decide

/-- 对同一用人单位逐项核定当前是否处于政府依法采取该项措施的期间。 -/
@[legal_model] def pay :
    LegalModel (FactStatus → FactStatus → (Measure → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_081", "2025-09-12", 46, "3"⟩,
       "突发公共卫生事件发生后，人民政府依法采取停工、停业措施期间，用人单位可以按照规定享受有关帮扶政策，并应当按照规定支付劳动者工资、发放生活费。"⟩
     methods := [.literal]
     conclusion := "事件发生后，依法停工或停业任一期间即可触发按规定支付工资、发放生活费的要求。"
     scopeNote := "只查触发条件。帮扶政策的享受不是支付前提，具体给付按相关规定另核。"
     assumptions := ["否认事件发生却确认对应停工或停业期间时保留未定。"]
     externalFacts := ["用人单位身份、事件已发生、各项政府措施的合法性和期间覆盖。"] },
   fun employer occurred active =>
     let current := wageMeasures.expected.foldr (fun m acc => (active m).or acc) .negated
     if employer ≠ .established ∨ (occurred = .negated ∧ current = .established)
     then .undetermined else occurred.and current⟩

example : pay.expected .established .negated (fun _ => .established) = .undetermined ∧
    pay.expected .established .established (fun m => if m = .work then .undetermined
      else .negated) = .undetermined := by decide

theorem pay_iff (e o : FactStatus) (active : Measure → FactStatus) :
    pay.expected e o active = .established ↔
      e = .established ∧ o = .established ∧
      (active .work = .established ∨ active .business = .established) := by
  simp only [pay, wageMeasures, List.foldr]
  cases e <;> cases o <;> cases active .work <;> cases active .business <;> decide

theorem classes_alone (other : Measure → FactStatus) :
    Measure.classes ∈ suspensions.expected ∧
    pay.expected .established .established (fun m => match m with
      | .classes => .established
      | .work | .business => .negated
      | _ => other m) = .negated := by
  exact ⟨by decide, rfl⟩

/-- 第49条。核查调整的依据及两类调整，不计算应定哪一级。 -/
@[legal_model] def adjustment :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_081", "2025-09-12", 49, "1"⟩,
       "县级以上人民政府应当及时组织专家对突发公共卫生事件事态发展进行分析研判，并根据研判结果调整应急响应的级别和应急处置措施"⟩
     methods := [.literal]
     conclusion := "政府须及时组织专家研判，响应级别和处置措施的调整都须依据研判结果。"
     scopeNote := "限县级以上人民政府，核对研判和调整要求的履行，不预设必须升降级。"
     externalFacts := ["政府资格、及时组织专家研判、级别及措施是否分别依研判结果处理。"] },
   fun g review level measures => if g = .established then
     FactStatus.all [review, level, measures] else .undetermined⟩

theorem adjustment_iff (g r l m : FactStatus) :
    adjustment.expected g r l m = .established ↔
      g = .established ∧ r = .established ∧ l = .established ∧ m = .established := by
  by_cases h : g = .established <;>
    simp [adjustment, h, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 有效控制后的解除响应宣布与停止执行，不含解除措施公告。 -/
@[legal_model] def release :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_081", "2025-09-12", 49, "1"⟩,
       "县级以上人民政府应当及时组织专家对突发公共卫生事件事态发展进行分析研判，并根据研判结果调整应急响应的级别和应急处置措施；突发公共卫生事件得到有效控制后，应当及时宣布解除应急响应，停止执行依法采取的应急处置措施。"⟩
     methods := [.literal]
     conclusion := "有效控制后须及时宣布解除响应并停止执行依法采取的措施，二者缺一不可。"
     scopeNote := "只评价有效控制后的履行，未确认控制时不判断能否解除。"
     externalFacts := ["县级以上政府身份、有效控制、及时宣布、停止执行。"] },
   fun g controlled announced stopped =>
     if g.and controlled = .established then announced.and stopped else .undetermined⟩

theorem release_iff (g c a s : FactStatus) :
    release.expected g c a s = .established ↔
      g = .established ∧ c = .established ∧ a = .established ∧ s = .established := by
  cases g <;> cases c <;> cases a <;> cases s <;> decide

theorem outside_government (g r l m : FactStatus) (h : g ≠ .established) :
    adjustment.expected g r l m = .undetermined ∧
    release.expected g r l m = .undetermined ∧ plan.expected g r l m = .undetermined ∧
    basicCare.expected g r l m = .undetermined := by
  cases g <;> cases r <;> simp_all [adjustment, release, plan, basicCare, FactStatus.and]

/-- 第8条最后一句。应对结束与数据处理目的均须查明。 -/
@[legal_model] def deletion : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_081", "2025-09-12", 8, "1"⟩,
       "突发公共卫生事件应对结束后，应当及时删除为应对突发公共卫生事件所处理的个人信息。"⟩
     methods := [.literal]
     conclusion := "应对结束且个人信息系为该应对而处理时，触发及时删除要求。"
     scopeNote := "仅查本句。其他删除依据、法定保存期限和实际删除另核。"
     externalFacts := ["应对是否结束、该个人信息的处理目的。"] },
   fun ended purpose => ended.and purpose⟩

theorem deletion_iff (e p : FactStatus) :
    deletion.expected e p = .established ↔ e = .established ∧ p = .established :=
  FactStatus.and_eq_established_iff _ _

/-- 第49条履行已核实，第8条仍需应对结束的证据。 -/
theorem release_and_data (g c a s : FactStatus)
    (h : release.expected g c a s = .established) :
    c = .established ∧ ∀ ended : FactStatus,
      deletion.expected ended .established = ended := by
  refine ⟨((release_iff g c a s).mp h).2.1, ?_⟩
  intro ended
  cases ended <;> rfl

/-- 对特定问题，先查传染病防治法有无适用的专门规定。
第三个输入为本法对应条件的判断。须转查特别规定或优先关系未明时，不直接输出本法结论。 -/
@[legal_model] def ordinaryRoute :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_081", "2025-09-12", 2, "2"⟩,
       "突发公共卫生事件的应对，适用本法；《中华人民共和国传染病防治法》对重大传染病疫情的应对作出专门规定的，适用其规定。"⟩
     methods := [.literal]
     conclusion := "重大传染病疫情与同一问题有专门规定须并存，才能据此转用专门规定。"
     scopeNote := "只对本法已有规定的问题筛查能否沿用本法判断，不计算特别法结果或两法均无规定的情形。"
     externalFacts := ["是否重大传染病疫情、传染病防治法是否就所问事项作出专门规定。"] },
   fun major special result =>
     if major.and special = .negated then result else .undetermined⟩

theorem ordinary_iff (m s r : FactStatus) :
    ordinaryRoute.expected m s r = .established ↔
      (m = .negated ∨ s = .negated) ∧ r = .established := by
  cases m <;> cases s <;> cases r <;> decide

/-- 即使停工事实已足以满足第46条文字条件，重大疫情中仍须先查特别规定。 -/
theorem special_pay (active : Measure → FactStatus) (h : active .work = .established) :
    let wage := pay.expected .established .established active
    ordinaryRoute.expected .established .negated wage = .established ∧
    ordinaryRoute.expected .established .undetermined wage = .undetermined ∧
    ordinaryRoute.expected .established .established wage = .undetermined := by
  have hw := (pay_iff .established .established active).mpr ⟨rfl, rfl, Or.inl h⟩
  dsimp only
  rw [hw]
  decide

-- 防止把相邻条文或同条不同项的定位误作本规则依据。
example :
    [ordinaryRoute.reading.source, deletion.reading.source, selection.reading.source,
     warning.reading.source, launch.reading.source, plan.reading.source,
     measureCheck.reading.source, health.reading.source, suspensions.reading.source,
     notice.reading.source, basicCare.reading.source, wageMeasures.reading.source,
     pay.reading.source, adjustment.reading.source, release.reading.source].map
       (fun s => (s.provision.article, s.provision.paragraph)) =
    [(2, "2"), (8, "1"), (9, "1"), (36, "2"), (38, "1"), (39, "1"),
     (39, "1"), (39, "1.4"), (39, "1.6"), (40, "2"), (46, "1"), (46, "3"),
     (46, "3"), (49, "1"), (49, "1")] := by rfl

end CnLaw.Semantics.PublicHealthEmergency.Response
