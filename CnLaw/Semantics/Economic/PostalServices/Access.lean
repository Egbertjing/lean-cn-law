import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国邮政法》营业场所撤销、停限办与快递准入
2015-04-24 第二次修正，同日施行。https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4a75c57f63864fc88e8ccfcca0e8c352.html

第9、15条分别查撤点和停限办。第51至53条分开查经营限制、申请条件和审查。
第55、56条再查具体业务。金额用分，期间用外部核定的计入日数。
三值判断只回答各自的问题，否定某一禁止事由不能推出获准经营。
-/

namespace CnLaw.Semantics.Economic.PostalServices.Access
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值逻辑的析取成立条件"]
private theorem pos (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "三值逻辑的合取否定条件"]
private theorem neg (x y : FactStatus) :
    x.and y = .negated ↔ x = .negated ∨ y = .negated := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "三值逻辑的否定展开"]
private theorem denied (x : FactStatus) : x.not = .established ↔ x = .negated := by
  cases x <;> decide

@[legal_auxiliary "将条件分支移入二元组投影"]
private theorem fstIf {α β : Type} (p : Prop) [Decidable p] (x y : α × β) :
    (if p then x else y).1 = if p then x.1 else y.1 := by split <;> rfl

@[legal_auxiliary "将条件分支移入二元组投影"]
private theorem sndIf {α β : Type} (p : Prop) [Decidable p] (x y : α × β) :
    (if p then x else y).2 = if p then x.2 else y.2 := by split <;> rfl

@[legal_auxiliary "未定分支不提供肯定证据"]
private theorem guarded (p : Prop) [Decidable p] (x : FactStatus) :
    (if p then x else FactStatus.undetermined) = .established ↔ p ∧ x = .established := by
  split <;> simp_all

/-- 撤销一个营业场所。先查事先书面告知，再按普遍服务属性查附加手续。 -/
@[legal_model] def withdrawal : LegalModel (FactStatus → FactStatus → FactStatus →
    FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_006", "2015-04-24", 9, "3"⟩,
        "邮政企业设置、撤销邮政营业场所，应当事先书面告知邮政管理部门；撤销提供邮政普遍服务的邮政营业场所，应当经邮政管理部门批准并予以公告。"⟩
     methods := [.literal]
     conclusion := "撤销也须事先书面告知。提供普遍服务的场所还须批准和公告。"
     scopeNote := "仅查邮政企业撤点的三项手续。主体不符或未核时不判。"
     externalFacts := ["邮政企业身份、是否提供普遍服务、事先书面告知邮政管理部门、该部门批准、公告。"] },
   fun postal universal notice approval announced =>
     if postal = .established then notice.and (universal.not.or (approval.and announced))
     else .undetermined⟩

theorem withdrawal_iff (p u n a b : FactStatus) :
    withdrawal.expected p u n a b = .established ↔
      p = .established ∧ n = .established ∧
        (u = .negated ∨ (a = .established ∧ b = .established)) := by
  cases p <;> simp [withdrawal, FactStatus.and_eq_established_iff, pos, denied]

theorem notice_alone (u : FactStatus) :
    withdrawal.expected .established u .established .negated .negated = u.not := by
  cases u <;> rfl

/-- 对一次停办或限办分别查缺批准和临时处置缺项。 -/
@[legal_model] structure Interruption where
  postal : FactStatus
  /-- 前两款业务之一。 -/
  covered : FactStatus
  temporary : FactStatus
  forceMajeure : FactStatus
  otherSpecialCause : FactStatus
  approved : FactStatus
  timelyNotice : FactStatus
  remedy : FactStatus
  reported : FactStatus

@[legal_model] def interruptionCheck : LegalModel (Interruption → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_006", "2015-04-24", 15, "3"⟩,
        "未经邮政管理部门批准，邮政企业不得停止办理或者限制办理前两款规定的业务；因不可抗力或者其他特殊原因暂时停止办理或者限制办理的，邮政企业应当及时公告，采取相应的补救措施，并向邮政管理部门报告。"⟩
     methods := [.literal, .systematic]
     conclusion := "一般停限办查有无批准。特殊原因须与暂时性同时成立，才另查公告、补救和报告三项。"
     scopeNote := "第一项为缺少所需批准，特殊临时情形仅凭本款不判审批。第二项为临时义务触发且未尽。"
     externalFacts := ["邮政企业、前两款业务、暂时性及原因、邮政管理部门批准和三项履行事实。"] },
   fun i =>
     if i.postal.and i.covered = .established then
       let special := i.temporary.and (i.forceMajeure.or i.otherSpecialCause)
       (if special = .negated then i.approved.not else .undetermined,
        special.and (i.timelyNotice.and (i.remedy.and i.reported)).not)
     else (.undetermined, .undetermined)⟩

theorem approval_missing_iff (i : Interruption) :
    (interruptionCheck.expected i).1 = .established ↔
      i.postal = .established ∧ i.covered = .established ∧
      (i.temporary = .negated ∨ (i.forceMajeure = .negated ∧ i.otherSpecialCause = .negated)) ∧
      i.approved = .negated := by
  simp [interruptionCheck, fstIf, guarded, FactStatus.and_eq_established_iff,
    neg, FactStatus.or_eq_negated_iff, denied, and_assoc]

theorem temporary_omission_iff (i : Interruption) :
    (interruptionCheck.expected i).2 = .established ↔
      i.postal = .established ∧ i.covered = .established ∧ i.temporary = .established ∧
      (i.forceMajeure = .established ∨ i.otherSpecialCause = .established) ∧
      (i.timelyNotice = .negated ∨ i.remedy = .negated ∨ i.reported = .negated) := by
  simp [interruptionCheck, sndIf, guarded, FactStatus.and_eq_established_iff, neg, denied, pos, and_assoc]

example : interruptionCheck.expected
    ⟨.established, .established, .established, .negated, .negated,
     .negated, .established, .established, .established⟩ = (.established, .negated) := by decide

/-- 即使已获批准并报告，遗漏补救仍触发第二项。 -/
example : interruptionCheck.expected
    ⟨.established, .established, .established, .established, .undetermined,
     .established, .established, .negated, .established⟩ = (.undetermined, .established) := by decide

/-- 同一拟经营的快递业务。并列输出无证经营禁令与外商投资经营禁令。 -/
@[legal_model] def entryBars : LegalModel (FactStatus → FactStatus → FactStatus →
    FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_006", "2015-04-24", 51, "2"⟩,
        "外商不得投资经营信件的国内快递业务。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_05_006", "2015-04-24", 51, "1"⟩,
        "经营快递业务，应当依照本法规定取得快递业务经营许可；未经许可，任何单位和个人不得经营快递业务。"⟩, .relatedProvision, "无证经营另行受禁。"⟩,
       ⟨⟨⟨.registered "cn_05_006", "2015-04-24", 51, "3"⟩,
        "国内快递业务，是指从收寄到投递的全过程均发生在中华人民共和国境内的快递业务。"⟩, .relatedProvision, "国内性按全过程认定。"⟩]
     conclusion := "外商投资经营信件快递且全过程在境内即触发第二款，取得许可不能排除。"
     scopeNote := "限快递业务，不由收寄地和投递地推断全程。"
     externalFacts := ["持有相应许可、外商投资经营、信件、从收寄到投递全过程在境内。"] },
   fun licensed foreignInvestment letter domestic =>
     (licensed.not, foreignInvestment.and (letter.and domestic))⟩

example : entryBars.expected .established .established .established .established =
    (.negated, .established) := by decide

theorem independent_bars (l f s d : FactStatus) :
    ((entryBars.expected l f s d).1 = .established ↔ l = .negated) ∧
    ((entryBars.expected l f s d).2 = .established ↔
      f = .established ∧ s = .established ∧ d = .established) := by
  simp [entryBars, denied, FactStatus.and_eq_established_iff]

theorem uncertain_transit (l : FactStatus) :
    (entryBars.expected l .established .established .undetermined).2 = .undetermined := rfl


/-- 每次核定一个申请范围。兼营时分项核对。 -/
@[legal_model, legal_non_action] inductive Scope where
  | provincial  -- 一个省级行政区域内
  | crossProvince  -- 跨省级行政区域
  | international  -- 国际快递
  deriving DecidableEq, Repr

@[legal_model] def floors : LegalModel (List (Scope × Nat)) :=
  ⟨{ source := ⟨⟨.registered "cn_05_006", "2015-04-24", 52, "1.2"⟩,
        "（二）在省、自治区、直辖市范围内经营的，注册资本不低于人民币五十万元，跨省、自治区、直辖市经营的，注册资本不低于人民币一百万元，经营国际快递业务的，注册资本不低于人民币二百万元；"⟩
     methods := [.literal]
     conclusion := "三档注册资本下限与各自经营范围配对，以分计。"
     scopeNote := "不累加各档金额，不推断兼营审批方式。" },
   [(.provincial, 50000000), (.crossProvince, 100000000), (.international, 200000000)]⟩

@[legal_model] def floorTerms : LegalModel.EnumerationMapping floors :=
  { entries := [
      ("在省、自治区、直辖市范围内经营的，注册资本不低于人民币五十万元", [(.provincial, 50000000)]),
      ("跨省、自治区、直辖市经营的，注册资本不低于人民币一百万元", [(.crossProvince, 100000000)]),
      ("经营国际快递业务的，注册资本不低于人民币二百万元", [(.international, 200000000)])] }

@[legal_model] def capital : LegalModel (Option Scope → Option Nat → FactStatus) :=
  ⟨{ source := floors.reading.source
     methods := [.literal]
     conclusion := "不低于含本数。按申请范围取对应下限。"
     scopeNote := "单查注册资本，不推断已实缴或已获许可。"
     externalFacts := ["申请范围和注册资本（分），未核定记为空。"] },
   fun scope amount =>
     match scope, amount with
     | some s, some n => .ofBool (floors.expected.any fun p => decide (p.1 = s ∧ p.2 ≤ n))
     | _, _ => .undetermined⟩

theorem capital_iff (s : Scope) (n : Nat) :
    capital.expected (some s) (some n) = .established ↔
      (s = .provincial ∧ 50000000 ≤ n) ∨ (s = .crossProvince ∧ 100000000 ≤ n) ∨
        (s = .international ∧ 200000000 ≤ n) := by
  cases s <;> simp [capital, floors, FactStatus.ofBool] <;> split <;> simp_all

theorem capital_edges (s : Scope) :
    let k := match s with
      | .provincial => 50000000
      | .crossProvince => 100000000
      | .international => 200000000
    capital.expected (some s) (some (k - 1)) = .negated ∧
    capital.expected (some s) (some k) = .established ∧
    capital.expected (some s) (some (k + 1)) = .established ∧
    capital.expected (some s) (some 0) = .negated ∧
    capital.expected (some s) (some 1) = .negated := by
  cases s <;> decide

theorem unknown_capital (s : Option Scope) (n : Option Nat) :
    capital.expected s none = .undetermined ∧ capital.expected none n = .undetermined := by
  cases s <;> exact ⟨rfl, rfl⟩

/-- 第52条其余条件。质量制度与操作规范、安全制度与措施均分开取证。 -/
@[legal_model] structure Qualifications where
  corporate : FactStatus
  capacity : FactStatus
  quality : FactStatus
  procedures : FactStatus
  safetySystem : FactStatus
  safeguards : FactStatus
  otherRequired : FactStatus

@[legal_model] def qualifies : LegalModel (Option Scope → Option Nat → Qualifications → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_006", "2015-04-24", 52, "1"⟩,
        "申请快递业务经营许可，应当具备下列条件:"⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_05_006", "2015-04-24", 52, "1.1"⟩,
        "（一）符合企业法人条件；"⟩, .relatedProvision, "企业法人条件。"⟩,
       ⟨floors.reading.source, .relatedProvision, "按地域和国际业务查资本。"⟩,
       ⟨⟨⟨.registered "cn_05_006", "2015-04-24", 52, "1.3"⟩,
        "（三）有与申请经营的地域范围相适应的服务能力；"⟩, .relatedProvision, "地域服务能力。"⟩,
       ⟨⟨⟨.registered "cn_05_006", "2015-04-24", 52, "1.4"⟩,
        "（四）有严格的服务质量管理制度和完备的业务操作规范；"⟩, .relatedProvision, "质量制度及操作规范。"⟩,
       ⟨⟨⟨.registered "cn_05_006", "2015-04-24", 52, "1.5"⟩,
        "（五）有健全的安全保障制度和措施；"⟩, .relatedProvision, "安全制度及措施。"⟩,
       ⟨⟨⟨.registered "cn_05_006", "2015-04-24", 52, "1.6"⟩,
        "（六）法律、行政法规规定的其他条件。"⟩, .relatedProvision, "其他法定条件另核。"⟩]
     conclusion := "六项均须具备，资本达标无法替代其他条件。"
     scopeNote := "只核申请条件，其他法定条件须独立查明。"
     externalFacts := ["同一申请范围的服务能力及其余各项事实。"] },
   fun s n q => FactStatus.all [q.corporate, capital.expected s n, q.capacity, q.quality,
     q.procedures, q.safetySystem, q.safeguards, q.otherRequired]⟩

theorem qualifications_iff (s : Scope) (n : Nat) (q : Qualifications) :
    qualifies.expected (some s) (some n) q = .established ↔
      q.corporate = .established ∧ capital.expected (some s) (some n) = .established ∧
      q.capacity = .established ∧ q.quality = .established ∧ q.procedures = .established ∧
      q.safetySystem = .established ∧ q.safeguards = .established ∧
      q.otherRequired = .established := by
  simp [qualifies, FactStatus.all, FactStatus.and_eq_established_iff]

example : qualifies.expected (some .international) (some 200000000)
    ⟨.established, .established, .established, .established,
     .established, .established, .undetermined⟩ = .undetermined := by decide


/-- 前两项事实分别为向所在地省级邮政管理机构、向国务院邮政管理部门申请。 -/
@[legal_model] def filing : LegalModel (Option Scope → FactStatus → FactStatus →
    FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_006", "2015-04-24", 53, "1"⟩,
        "申请快递业务经营许可，在省、自治区、直辖市范围内经营的，应当向所在地的省、自治区、直辖市邮政管理机构提出申请，跨省、自治区、直辖市经营或者经营国际快递业务的，应当向国务院邮政管理部门提出申请；申请时应当提交申请书和有关申请材料。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨floors.reading.source, .relatedProvision, "按同一经营范围分流。"⟩]
     conclusion := "省内向所在地省级机构申请，跨省和国际向国务院邮政管理部门申请。均须申请书和有关材料。"
     scopeNote := "不由提交推断受理。是否另向其他机关提交不改变本项。"
     externalFacts := ["申请范围、两处提交事实、该次申请是否附申请书及有关申请材料。"] },
   fun s localOffice national form materials =>
     let destination := match s with
       | some .provincial => localOffice
       | some .crossProvince | some .international => national
       | none => .undetermined
     destination.and (form.and materials)⟩

theorem filing_iff (s : Option Scope) (p c f m : FactStatus) :
    filing.expected s p c f m = .established ↔
      ((s = some .provincial ∧ p = .established) ∨
       ((s = some .crossProvince ∨ s = some .international) ∧ c = .established)) ∧
      f = .established ∧ m = .established := by
  cases s with
  | none => simp [filing, FactStatus.and_eq_established_iff]
  | some s => cases s <;> simp [filing, FactStatus.and_eq_established_iff]

/-- 已受理并作出决定。只查受理至决定的法定计入日数。 -/
@[legal_model] def timely : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_006", "2015-04-24", 53, "2"⟩,
        "受理申请的邮政管理部门应当自受理申请之日起四十五日内进行审查，作出批准或者不予批准的决定。予以批准的，颁发快递业务经营许可证；不予批准的，书面通知申请人并说明理由。"⟩
     methods := [.literal]
     conclusion := "自受理起四十五日内含第四十五日，批准和不予批准适用同一上限。"
     scopeNote := "不从提交日计时，不自行折算工作日、除外期间或顺延。"
     externalFacts := ["依法计入的日数，起止或计日依据未核时为空。"] },
   fun elapsed => match elapsed with
     | none => .undetermined
     | some d => .ofBool (decide (d ≤ 45))⟩

theorem late_iff (d : Nat) :
    timely.expected (some d) = .negated ↔ 46 ≤ d := by
  by_cases h : d ≤ 45 <;> simp [timely, h, FactStatus.ofBool] <;> omega

/-- 已作决定的审查和后续手续。granted 的否定表示已作不予批准决定。 -/
@[legal_model] structure Decision where
  countedDays : Option Nat
  securityConsidered : FactStatus
  consulted : FactStatus
  granted : FactStatus
  issued : FactStatus
  writtenRefusal : FactStatus
  reasons : FactStatus

@[legal_model] def procedure : LegalModel (Decision → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_006", "2015-04-24", 53, "3"⟩,
        "邮政管理部门审查快递业务经营许可的申请，应当考虑国家安全等因素，并征求有关部门的意见。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨timely.reading.source, .relatedProvision, "决定期限与决定后两种手续。"⟩]
     conclusion := "审查须考虑国家安全等因素并征求意见。限内决定后，批准须发证，不批准须书面通知并说明理由。"
     scopeNote := "只查已受理案件。结果不明或发证与书面拒绝相冲突时不作综合判断。期限只约束审查决定。"
     externalFacts := ["同一决定的计入日数、审查事实、决定方向、发证、书面不予批准通知及说明理由。"] },
   fun d =>
     let steps := match d.granted with
       | .established => if d.writtenRefusal = FactStatus.established then .undetermined else d.issued
       | .negated => if d.issued = FactStatus.established then .undetermined else d.writtenRefusal.and d.reasons
       | .undetermined => .undetermined
     if steps = .undetermined then .undetermined
     else (timely.expected d.countedDays).and
       (d.securityConsidered.and (d.consulted.and steps))⟩

theorem decision_deadline (d : Decision) (h : procedure.expected d = .established) :
    procedure.expected {d with countedDays := some 44} = .established ∧
    procedure.expected {d with countedDays := some 45} = .established ∧
    procedure.expected {d with countedDays := some 46} = .negated ∧
    procedure.expected {d with countedDays := none} = .undetermined := by
  simp only [procedure] at h ⊢
  generalize (match d.granted with
    | .established => if d.writtenRefusal = FactStatus.established then FactStatus.undetermined else d.issued
    | .negated => if d.issued = FactStatus.established then .undetermined else d.writtenRefusal.and d.reasons
    | .undetermined => .undetermined) = steps at h ⊢
  split at h
  · contradiction
  · rename_i hs
    rw [FactStatus.and_eq_established_iff] at h
    simp [hs, h.2, timely, FactStatus.ofBool, FactStatus.and_established]

theorem grant_steps (n : Option Nat) (s c i : FactStatus) :
    procedure.expected ⟨n, s, c, .established, i, .negated, .undetermined⟩ = .established ↔
      timely.expected n = .established ∧ s = .established ∧ c = .established ∧
      i = .established := by
  cases i <;> simp [procedure, FactStatus.and_eq_established_iff]

theorem refusal_steps (n : Option Nat) (w r : FactStatus) :
    procedure.expected ⟨n, .established, .established, .negated, .negated, w, r⟩ = .established ↔
      timely.expected n = .established ∧ w = .established ∧ r = .established := by
  simp only [procedure]
  generalize timely.expected n = t
  cases w <;> cases r <;> cases t <;> decide

example : procedure.expected
    ⟨some 45, .established, .established, .established, .established, .negated, .undetermined⟩ =
    .established := by decide

example : procedure.expected
    ⟨some 45, .established, .established, .negated, .established, .established, .established⟩ =
    .undetermined := by decide

/-- 第54条所称快递企业。专营信件与国家机关公文是两条独立禁止事由。 -/
@[legal_model] def carriageBar : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_006", "2015-04-24", 55, "1"⟩,
        "快递企业不得经营由邮政企业专营的信件寄递业务，不得寄递国家机关公文。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_05_006", "2015-04-24", 5, "1"⟩,
        "国务院规定范围内的信件寄递业务，由邮政企业专营。"⟩, .relatedProvision, "专营限国务院规定的信件寄递范围。"⟩,
       ⟨⟨⟨.registered "cn_05_006", "2015-04-24", 54, "1"⟩,
        "邮政企业以外的经营快递业务的企业（以下称快递企业）"⟩, .relatedProvision, "限定快递企业主体。"⟩]
     conclusion := "对快递企业，经营专营信件寄递或寄递国家机关公文任一即受禁。"
     scopeNote := "主体未确认或不符不判。专营范围不由信件属性直接推定。"
     externalFacts := ["快递企业身份、是否经营专营信件寄递业务、是否寄递国家机关公文。"] },
   fun courier reserved official =>
     if courier = FactStatus.established then reserved.or official else .undetermined⟩

theorem carriage_iff (c r o : FactStatus) :
    carriageBar.expected c r o = .established ↔
      c = .established ∧ (r = .established ∨ o = .established) := by
  simp [carriageBar, guarded, pos]

/-- 快递企业已经营信件快递业务。分别查未按要求标注与打包作包裹寄递。 -/
@[legal_model] def letterHandling : LegalModel (FactStatus → FactStatus → FactStatus →
    FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_006", "2015-04-24", 56, "1"⟩,
        "快递企业经营邮政企业专营业务范围以外的信件快递业务，应当在信件封套的显著位置标注信件字样。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_05_006", "2015-04-24", 56, "2"⟩,
        "快递企业不得将信件打包后作为包裹寄递。"⟩, .relatedProvision, "打包作包裹寄递的禁令无专营范围限定。"⟩,
       ⟨carriageBar.reading.source, .relatedProvision, "另查专营禁令。"⟩]
     conclusion := "仅范围外信件查显著标注缺失。打包作包裹寄递独立受禁。"
     scopeNote := "对象为信件。快递企业身份不符或未核时两项均未定。"
     externalFacts := ["快递企业身份、是否在专营范围内、封套显著位置标注信件字样、打包后作为包裹寄递。"] },
   fun courier reserved marked packed =>
     if courier = FactStatus.established then (reserved.not.and marked.not, packed)
     else (.undetermined, .undetermined)⟩

theorem missing_mark_iff (c r m p : FactStatus) :
    (letterHandling.expected c r m p).1 = .established ↔
      c = .established ∧ r = .negated ∧ m = .negated := by
  simp [letterHandling, fstIf, guarded, FactStatus.and_eq_established_iff, denied]

theorem marking_no_defence (r : FactStatus) :
    carriageBar.expected .established r .established = .established ∧
    letterHandling.expected .established r .established .established = (.negated, .established) := by
  cases r <;> decide

theorem outside_subject (c r o m p : FactStatus) (h : c ≠ .established) :
    carriageBar.expected c r o = .undetermined ∧
    letterHandling.expected c r m p = (.undetermined, .undetermined) := by
  simp [carriageBar, letterHandling, h]

/-- 核对主引与辅引的条款路径，防止相邻条号误植而计算结果不变。 -/
example :
    let readings := [withdrawal.reading, interruptionCheck.reading, entryBars.reading,
      qualifies.reading, filing.reading, procedure.reading, carriageBar.reading, letterHandling.reading]
    readings.map (fun r => (r.source :: r.supporting.map (·.source)).map
      (fun s => (s.provision.article, s.provision.paragraph))) =
      [[(9, "3")], [(15, "3")], [(51, "2"), (51, "1"), (51, "3")],
       [(52, "1"), (52, "1.1"), (52, "1.2"), (52, "1.3"), (52, "1.4"), (52, "1.5"), (52, "1.6")],
       [(53, "1"), (52, "1.2")], [(53, "3"), (53, "2")],
       [(55, "1"), (5, "1"), (54, "1")], [(56, "1"), (56, "2"), (55, "1")]] := by decide

end CnLaw.Semantics.Economic.PostalServices.Access
