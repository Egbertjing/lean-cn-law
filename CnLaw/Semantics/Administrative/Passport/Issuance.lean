import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Administrative.PublicServices.Identity

/-!
# 《中华人民共和国护照法》签发、换补与拒发
2006-04-29 通过，2007-01-01 施行。https://www.nia.gov.cn/n741440/n741547/c1014017/content.html

第3、4、7条按证种核权限与年限，第10、11、16条区分申请、宣布及效力，
第13、14条分别核当前事由与各次事件的期间。每次查同一申请或同一本证件。
未核定事实用三值，未核定年龄、日期用 none。第6条沿用原专题。
-/

namespace CnLaw.Semantics.Passport.Issuance
open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_auxiliary "用于分解三值析取的确证条件"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 依次为普通、外交、公务护照。 -/
@[legal_model, legal_non_action] inductive Kind where
  | ordinary | diplomatic | service
  deriving DecidableEq, Repr

@[legal_model] def kinds : LegalModel (List Kind) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2007-01-01", 3, "1"⟩,
       "护照分为普通护照、外交护照和公务护照。"⟩
     methods := [.literal]
     conclusion := "按三种护照分别检查签发权限。"
     scopeNote := "不含旅行证、出入境通行证。" },
   [.ordinary, .diplomatic, .service]⟩

@[legal_model] def kindTerms : LegalModel.EnumerationMapping kinds :=
  { entries := [("普通护照", [.ordinary]), ("外交护照", [.diplomatic]), ("公务护照", [.service])] }

/-- 针对同一机关核查。地方公安项含县级以上及出入境管理职能，外事项限
省、自治区、直辖市和设区的市政府外事部门。委托仅指本次签发权限。 -/
@[legal_model] structure Authority where
  ministryExitEntry : FactStatus
  localExitEntry : FactStatus
  policeMandate : FactStatus
  foreignMinistry : FactStatus
  embassyOrConsulate : FactStatus
  otherPost : FactStatus
  localForeignAffairs : FactStatus
  foreignMandate : FactStatus

/-- 输入一致性检查，统计被同时确证的互斥机关身份，不计委托事实。 -/
@[legal_model] def identities (a : Authority) : Nat :=
  [a.ministryExitEntry, a.localExitEntry, a.foreignMinistry, a.embassyOrConsulate,
    a.otherPost, a.localForeignAffairs].count .established

@[legal_model] def issuer : LegalModel (Kind → Authority → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2007-01-01", 4, "1"⟩,
       "普通护照由公安部出入境管理机构或者公安部委托的县级以上地方人民政府公安机关出入境管理机构以及中华人民共和国驻外使馆、领馆和外交部委托的其他驻外机构签发。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_048", "2007-01-01", 4, "2"⟩,
       "外交护照由外交部签发。"⟩, .relatedProvision, "外交护照仅由外交部签发。"⟩,
       ⟨⟨⟨.registered "cn_04_048", "2007-01-01", 4, "3"⟩,
       "公务护照由外交部、中华人民共和国驻外使馆、领馆或者外交部委托的其他驻外机构以及外交部委托的省、自治区、直辖市和设区的市人民政府外事部门签发。"⟩, .relatedProvision, "公务护照还涉及地方外事部门的委托。"⟩]
     conclusion := "使领馆可签普通和公务护照。其他驻外机构须有外交部委托。地方公安和地方外事分别核相应委托。"
     scopeNote := "判断法定权限类别，不推断实际管辖或是否应签发。"
     assumptions := ["单一签发机关同时被确认为数种互斥身份时，退回核实。"]
     externalFacts := ["按同一机关及所查证种核定身份、层级、职能和授权范围。相互冲突的身份材料须作未核定处理。"] },
   fun k a =>
     if identities a > 1 then .undetermined else
     let abroad := a.embassyOrConsulate.or (a.otherPost.and a.foreignMandate)
     match k with
     | .ordinary => (a.ministryExitEntry.or (a.localExitEntry.and a.policeMandate)).or abroad
     | .diplomatic => a.foreignMinistry
     | .service => (a.foreignMinistry.or abroad).or (a.localForeignAffairs.and a.foreignMandate)⟩

theorem ordinary_iff (a : Authority) (h : identities a ≤ 1) :
    issuer.expected .ordinary a = .established ↔
      (a.ministryExitEntry = .established ∨
        a.localExitEntry = .established ∧ a.policeMandate = .established) ∨
      a.embassyOrConsulate = .established ∨
        a.otherPost = .established ∧ a.foreignMandate = .established := by
  simp only [issuer, Nat.not_lt.mpr h, ↓reduceIte, either, FactStatus.and_eq_established_iff]

theorem service_iff (a : Authority) (h : identities a ≤ 1) :
    issuer.expected .service a = .established ↔
      (a.foreignMinistry = .established ∨ a.embassyOrConsulate = .established ∨
        a.otherPost = .established ∧ a.foreignMandate = .established) ∨
      a.localForeignAffairs = .established ∧ a.foreignMandate = .established := by
  simp only [issuer, Nat.not_lt.mpr h, ↓reduceIte, either, FactStatus.and_eq_established_iff]

theorem conflicting_identity (a : Authority) (k : Kind) (h : 2 ≤ identities a) :
    issuer.expected k a = .undetermined := by
  have h' : identities a > 1 := h
  simp only [issuer, h', ↓reduceIte]

/-- 仅具其他驻外机构身份时，即使受托也不取得外交护照签发权。 -/
theorem delegated_post (mandate : FactStatus) :
    let a : Authority := ⟨.negated, .negated, .negated, .negated, .negated,
      .established, .negated, mandate⟩
    kinds.expected.map (fun k => issuer.expected k a) = [mandate, .negated, mandate] := by
  cases mandate <;> rfl

@[legal_model] def termYears : LegalModel (Kind → Option Nat → Option Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2007-01-01", 7, "2"⟩,
       "普通护照的有效期为：护照持有人未满十六周岁的五年，十六周岁以上的十年。"⟩
     methods := [.literal]
     conclusion := "未满与以上互补，满十六周岁当日归入十年档。复用普通护照的周岁分档。"
     scopeNote := "只返回本款规定的年数。其他证种或年龄不明不据此给出年限。"
     externalFacts := ["适用时点已满周岁数。"] },
   fun k age => if k = .ordinary then age.map PublicServices.OrdinaryPassport.years else none⟩

theorem duration_iff (k : Kind) (a n : Nat) :
    termYears.expected k (some a) = some n ↔
      k = .ordinary ∧ ((a ≤ 15 ∧ n = 5) ∨ (16 ≤ a ∧ n = 10)) := by
  cases k <;> simp [termYears, PublicServices.OrdinaryPassport.years] <;> split <;> omega

theorem no_duration_iff (k : Kind) (a : Option Nat) :
    termYears.expected k a = none ↔ k ≠ .ordinary ∨ a = none := by
  cases k <;> cases a <;> simp [termYears]

example : [15, 16, 17].map (fun a => termYears.expected .ordinary (some a)) =
    [some 5, some 10, some 10] := by decide

/-- 登记事项变更时，检查持证人是否完成本条所要求的申请。 -/
@[legal_model] def endorsement : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2007-01-01", 10, "1"⟩,
       "护照持有人所持护照的登记事项发生变更时，应当持相关证明材料，向护照签发机关申请护照变更加注。"⟩
     methods := [.literal]
     conclusion := "变更触发申请义务。核实已持证明材料且向签发机关提出变更加注申请，方确认履行。"
     scopeNote := "只核已触发且已履行这一组合，不判断是否批准。"
     externalFacts := ["登记事项变更、持相关证明、向签发机关申请加注。"] },
   fun changed proof filed => changed.and (proof.and filed)⟩

theorem endorsement_iff (c p f : FactStatus) :
    endorsement.expected c p f = .established ↔
      c = .established ∧ p = .established ∧ f = .established := by
  simp only [endorsement, FactStatus.and_eq_established_iff]

/-- 同一证件的遗失、被盗事实供换补申请及作废程序共用。 -/
@[legal_model] structure Missing where
  lost : FactStatus
  stolen : FactStatus

@[legal_model] structure Replacement where
  nearExpiry : FactStatus
  pagesNearlyUsed : FactStatus
  damaged : FactStatus
  unusable : FactStatus
  missing : Missing
  otherJustifiedNeed : FactStatus

@[legal_model] def mayApply : LegalModel (Replacement → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2007-01-01", 11, "1"⟩,
       "有下列情形之一的，护照持有人可以按照规定申请换发或者补发护照：\n（一）护照有效期即将届满的；\n（二）护照签证页即将使用完毕的；\n（三）护照损毁不能使用的；\n（四）护照遗失或者被盗的；\n（五）有正当理由需要换发或者补发护照的其他情形。"⟩
     methods := [.literal]
     conclusion := "五项择一。损毁须达到不能使用，遗失与被盗任一即足，其他情形须有正当理由且确有换补需要。"
     scopeNote := "仅核持有人申请事由，不决定换发或补发的具体路径及结果。"
     externalFacts := ["即将届满、签证页即将用完、损毁及其后果、遗失、被盗、其他正当需要。"] },
   fun r => (r.nearExpiry.or r.pagesNearlyUsed).or
     ((r.damaged.and r.unusable).or
       ((r.missing.lost.or r.missing.stolen).or r.otherJustifiedNeed))⟩

theorem application_iff (r : Replacement) :
    mayApply.expected r = .established ↔
      (r.nearExpiry = .established ∨ r.pagesNearlyUsed = .established) ∨
      (r.damaged = .established ∧ r.unusable = .established) ∨
      (r.missing.lost = .established ∨ r.missing.stolen = .established) ∨
      r.otherJustifiedNeed = .established := by
  simp only [mayApply, either, FactStatus.and_eq_established_iff]

@[legal_model] def declarationGround : LegalModel (Missing → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2007-01-01", 16, "1"⟩,
       "护照持有人丧失中华人民共和国国籍，或者护照遗失、被盗等情形，由护照签发机关宣布该护照作废。"⟩
     methods := [.literal]
     conclusion := "丧失国籍、遗失或被盗均触发签发机关宣布作废的规定。等字所及其他情形须另核。"
     scopeNote := "判断宣布事由，不能据此认定已经宣布。"
     externalFacts := ["同一证件的遗失或被盗、持有人丧失国籍、另有依据的其他同类情形。"] },
   fun m lossOfNationality other => (m.lost.or m.stolen).or (lossOfNationality.or other)⟩

@[legal_model] def invalid : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2007-01-01", 16, "2"⟩,
       "伪造、变造、骗取或者被签发机关宣布作废的护照无效。"⟩
     methods := [.literal]
     conclusion := "伪造、变造、骗取或签发机关已宣布作废任一成立即无效。"
     scopeNote := "只判断本款无效事由，均否定不能推出护照仍在有效期内。"
     externalFacts := ["伪造、变造、骗取、签发机关实际宣布作废。"] },
   fun forged altered fraud declared => (forged.or altered).or (fraud.or declared)⟩

theorem missing_routes (r : Replacement) (n o : FactStatus)
    (h : r.missing.lost = .established ∨ r.missing.stolen = .established) :
    mayApply.expected r = .established ∧ declarationGround.expected r.missing n o = .established := by
  simp only [application_iff, declarationGround, either, h, true_or, or_true, and_self]

theorem invalid_iff (f a b d : FactStatus) :
    invalid.expected f a b d = .established ↔
      (f = .established ∨ a = .established) ∨ b = .established ∨ d = .established := by
  simp only [invalid, either]

theorem lost_pending (n o : FactStatus) :
    declarationGround.expected ⟨.established, .negated⟩ n o = .established ∧
    invalid.expected .negated .negated .negated .undetermined = .undetermined := by
  cases n <;> cases o <;> decide

/-- 第13条同一申请的七项。第五项须核法院通知的内容，第七项须核主管部门判断。 -/
@[legal_model] structure Current where
  lacksNationality : FactStatus
  cannotProveIdentity : FactStatus
  falseApplication : FactStatus
  servingSentence : FactStatus
  civilExitNotice : FactStatus
  criminalDefendant : FactStatus
  suspect : FactStatus
  departmentFindsSecurityRisk : FactStatus
  departmentFindsMajorLoss : FactStatus

@[legal_model] def refusal : LegalModel (Current → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2007-01-01", 13, "1"⟩,
       "申请人有下列情形之一的，护照签发机关不予签发护照：\n（一）不具有中华人民共和国国籍的；\n（二）无法证明身份的；\n（三）在申请过程中弄虚作假的；\n（四）被判处刑罚正在服刑的；\n（五）人民法院通知有未了结的民事案件不能出境的；\n（六）属于刑事案件被告人或者犯罪嫌疑人的；\n（七）国务院有关主管部门认为出境后将对国家安全造成危害或者对国家利益造成重大损失的。"⟩
     methods := [.literal]
     conclusion := "七项任一成立即不予签发。被告人与犯罪嫌疑人择一，两种主管部门判断也择一。"
     scopeNote := "仅核本条，身份举证能力待核时，不直接认定无法证明身份。"
     externalFacts := ["国籍、身份举证能力、申请造假、正在服刑、人民法院通知因未结民事案件不能出境、刑事身份、国务院有关主管部门对出境后危害或重大损失的判断。"] },
   fun c => (c.lacksNationality.or c.cannotProveIdentity).or
     ((c.falseApplication.or c.servingSentence).or
       (c.civilExitNotice.or ((c.criminalDefendant.or c.suspect).or
         (c.departmentFindsSecurityRisk.or c.departmentFindsMajorLoss))))⟩

theorem refusal_iff (c : Current) :
    refusal.expected c = .established ↔
      (c.lacksNationality = .established ∨ c.cannotProveIdentity = .established) ∨
      (c.falseApplication = .established ∨ c.servingSentence = .established) ∨
      c.civilExitNotice = .established ∨ (c.criminalDefendant = .established ∨ c.suspect = .established) ∨
      c.departmentFindsSecurityRisk = .established ∨ c.departmentFindsMajorLoss = .established := by
  simp only [refusal, either]

theorem clear_iff (c : Current) :
    refusal.expected c = .negated ↔
      (c.lacksNationality = .negated ∧ c.cannotProveIdentity = .negated) ∧
      (c.falseApplication = .negated ∧ c.servingSentence = .negated) ∧
      c.civilExitNotice = .negated ∧ (c.criminalDefendant = .negated ∧ c.suspect = .negated) ∧
      c.departmentFindsSecurityRisk = .negated ∧ c.departmentFindsMajorLoss = .negated := by
  simp only [refusal, FactStatus.or_eq_negated_iff]

/-- 一个起算事件。起算日未核或尚未发生时不给日期。末日是个案确定的最后一日。 -/
@[legal_model] structure Clock where
  start : Option Ymd
  last : Option Ymd

/-- 起日计入，按自然月计算最后一日。末日未核时只取所有合限期间的共同结论。 -/
@[legal_model] def window (today : Ymd) (clock : Clock) : FactStatus :=
  match clock.start with
  | none => .undetermined
  | some start =>
    if !today.valid || !start.valid || today.lt start then .undetermined
    else
      match start.addMonthsInclusive? 6, start.addMonthsInclusive? 36 with
      | some lo, some hi =>
        match clock.last with
        | some stop =>
          if stop.valid && lo.le stop && stop.le hi then .ofBool (today.le stop)
          else .undetermined
        | none =>
          if today.le lo then .established
          else if hi.lt today then .negated else .undetermined
      | _, _ => .undetermined

/-- 两类事件独立计期。遣返各项均指因该原因被遣返回国，不能仅据违法行为认定。 -/
@[legal_model] structure History where
  borderCrimePunished : FactStatus
  completion : Clock
  returnedForExit : FactStatus
  returnedForStay : FactStatus
  returnedForWork : FactStatus
  returnHome : Clock

@[legal_model] def temporary : LegalModel (Ymd → History → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2007-01-01", 14, "1"⟩,
       "申请人有下列情形之一的，护照签发机关自其刑罚执行完毕或者被遣返回国之日起六个月至三年以内不予签发护照：\n（一）因妨害国（边）境管理受到刑事处罚的；\n（二）因非法出境、非法居留、非法就业被遣返回国的。"⟩
     methods := [.literal]
     conclusion := "妨害国（边）境管理受刑事处罚按刑罚执行完毕日起算，三类遣返按被遣返回国日起算。六个月为期间下限，三年为上限，均含本数。"
     scopeNote := "各查一次事件，不为多次事件另设合并规则。起日未核、倒序、日期无效或个案末日越界时该期间未决。"
     assumptions := ["起日计入，三年按36个自然月，采用内核包含起日的月末处理。按日比较，末日计入，不推定具体裁量期限或假日顺延。"]
     externalFacts := ["核查日、处罚原因、遣返原因、对应事件的实际日期及个案末日。"] },
   fun d h => (h.borderCrimePunished.and (window d h.completion)).or
     (((h.returnedForExit.or h.returnedForStay).or h.returnedForWork).and (window d h.returnHome))⟩

theorem temporary_iff (d : Ymd) (h : History) :
    temporary.expected d h = .established ↔
      (h.borderCrimePunished = .established ∧ window d h.completion = .established) ∨
      (((h.returnedForExit = .established ∨ h.returnedForStay = .established) ∨
        h.returnedForWork = .established) ∧ window d h.returnHome = .established) := by
  simp only [temporary, either, FactStatus.and_eq_established_iff]

theorem unknown_start (d : Ymd) (stop : Option Ymd) :
    window d ⟨none, stop⟩ = .undetermined := by rfl

theorem invalid_calendar (d s : Ymd) (stop : Option Ymd)
    (h : d.valid = false ∨ s.valid = false ∨ d.lt s = true) :
    window d ⟨some s, stop⟩ = .undetermined := by
  rcases h with h | h | h <;> simp [window, h]

/-- 已知末日时，须同时通过合法日期、上下界与核查日检验。 -/
theorem known_end (d s lo hi e : Ymd)
    (hd : d.valid = true) (hs : s.valid = true) (ord : d.lt s = false)
    (l : s.addMonthsInclusive? 6 = some lo) (u : s.addMonthsInclusive? 36 = some hi) :
    window d ⟨some s, some e⟩ =
      if e.valid ∧ lo.le e ∧ e.le hi then FactStatus.ofBool (d.le e) else .undetermined := by
  simp [window, hd, hs, ord, l, u, and_assoc]

theorem unknown_end (d s lo hi : Ymd)
    (hd : d.valid = true) (hs : s.valid = true) (ord : d.lt s = false)
    (l : s.addMonthsInclusive? 6 = some lo) (u : s.addMonthsInclusive? 36 = some hi) :
    (window d ⟨some s, none⟩ = .established ↔ d.le lo = true) ∧
    (window d ⟨some s, none⟩ = .negated ↔ d.le lo = false ∧ hi.lt d = true) := by
  cases a : d.le lo <;> cases b : hi.lt d <;> simp [window, hd, hs, ord, l, u, a, b]

/-- 只合并两个拒发依据，不据此作准予决定。 -/
@[legal_model] def combined : LegalModel (Current → Ymd → History → FactStatus) :=
  ⟨{ source := temporary.reading.source
     methods := [.systematic]
     supporting := [⟨refusal.reading.source, .relatedProvision, "另核第十三条独立拒发事由。"⟩]
     conclusion := "期间届满不排除仍有其他拒发事由。"
     scopeNote := "同一核查日的当前事由及两类历史事件。正在服刑与已执行完毕如同时确证，须属不同刑罚。"
     externalFacts := ["各项证据按事件区分，同一事件矛盾材料留待核实。"] },
   fun c d h => (refusal.expected c).or (temporary.expected d h)⟩

theorem independent_bars (c : Current) (d : Ymd) (h : History) :
    (combined.expected c d h = .established ↔
      refusal.expected c = .established ∨ temporary.expected d h = .established) ∧
    (combined.expected c d h = .negated ↔
      refusal.expected c = .negated ∧ temporary.expected d h = .negated) :=
  ⟨either _ _, FactStatus.or_eq_negated_iff _ _⟩

example :
    let c : Clock := ⟨some ⟨2024, 1, 1⟩, none⟩
    [⟨2024, 6, 29⟩, ⟨2024, 6, 30⟩, ⟨2024, 7, 1⟩,
     ⟨2026, 12, 30⟩, ⟨2026, 12, 31⟩, ⟨2027, 1, 1⟩].map (fun d => window d c) =
      [.established, .established, .undetermined, .undetermined, .undetermined, .negated] := by decide

example :
    [⟨2024, 6, 29⟩, ⟨2024, 6, 30⟩, ⟨2024, 7, 1⟩, ⟨2026, 12, 30⟩,
      ⟨2026, 12, 31⟩, ⟨2027, 1, 1⟩, ⟨2025, 2, 29⟩].map
      (fun e => window ⟨2024, 7, 1⟩ ⟨some ⟨2024, 1, 1⟩, some e⟩) =
      [.undetermined, .negated, .established, .established, .established,
       .undetermined, .undetermined] := by decide

-- 刑罚执行完毕后已过最长期间，近期遣返仍可独立触发。仅变更遣返原因。
example :
    let check := fun work => temporary.expected ⟨2026, 1, 1⟩
      ⟨.established, ⟨some ⟨2022, 1, 1⟩, none⟩, .negated, .negated, work,
        ⟨some ⟨2025, 12, 31⟩, none⟩⟩
    [FactStatus.established, .undetermined, .negated].map check =
      [.established, .undetermined, .negated] := by decide

-- 交叉核对证种、三款签发权限及各后续规则的定位，防止条号漂移。
example :
    let refs := [kinds.reading.source, issuer.reading.source] ++
      issuer.reading.supporting.map (·.source) ++
      [termYears.reading.source, endorsement.reading.source, mayApply.reading.source,
       refusal.reading.source, temporary.reading.source, declarationGround.reading.source,
       invalid.reading.source]
    refs.map (fun r => (r.provision.article, r.provision.paragraph)) =
      [(3,"1"), (4,"1"), (4,"2"), (4,"3"), (7,"2"), (10,"1"), (11,"1"),
       (13,"1"), (14,"1"), (16,"1"), (16,"2")] := by decide

end CnLaw.Semantics.Passport.Issuance
