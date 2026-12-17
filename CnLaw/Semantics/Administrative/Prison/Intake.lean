import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国监狱法》交付执行、收监和申诉控告
2026-04-30 修订，2026-11-01 施行。https://sfj.pds.gov.cn/contents/14274/1033.html
第31至34、36、37、39、40条。先核交付，再区分初审、补正和检察监督，最后核收监后义务。
每次只看同一罪犯、同一次程序。期间输入已按适用日历核定，未知留空，不接受裸日期。
-/
namespace CnLaw.Semantics.Administrative.Prison.Intake
open CnLaw CnLaw.Organization

/-- 非负期间按完整日历月及余日计。由外部核准起点、对应日、顺延及余日归属，余日为0至30。 -/
@[legal_model] structure Span where
  months : Nat
  days : Fin 31

/-- 余日非零时，恰满上限月数就已经超期。 -/
@[legal_model] def withinMonths (limit : Nat) : Option Span → FactStatus
  | none => .undetermined
  | some s => if s.months < limit ∨ (s.months = limit ∧ s.days = 0) then .established else .negated

/-- 交付前的余刑。只判断本法短刑门槛，另列刑诉法明示的有期徒刑适用范围。 -/
@[legal_model] def shortTerm : LegalModel (Option Span → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_022", "2026-04-30", 31, "3"⟩,
        "罪犯在被交付执行刑罚前，剩余刑期在三个月以下的，由看守所代为执行。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_09_001", "2018-10-26", 264, "2"⟩,
       "对被判处有期徒刑的罪犯，在被交付执行刑罚前，剩余刑期在三个月以下的，由看守所代为执行。"⟩,
       .companionNorm, "刑诉法明确有期徒刑。拘役及无确定余刑者不能直接代入。"⟩]
     conclusion := "交付前余刑三个月以下含本数，进入看守所代执行分支。"
     scopeNote := "只核余刑数值。刑种、是否仍有刑罚待执行另查。" },
   withinMonths 3⟩

theorem remaining_limit (m : Nat) (d : Fin 31) :
    shortTerm.expected (some ⟨m,d⟩) = .established ↔ m ≤ 2 ∨ (m = 3 ∧ d = 0) := by
  simp [shortTerm, withinMonths]
  omega

/-- 单独保留余刑门槛。刑种未核、余刑为零或与有期徒刑不符时不据此选择机关。 -/
@[legal_model] def detentionCentre : LegalModel (FactStatus → Option Span → FactStatus) :=
  ⟨{ source := shortTerm.reading.source
     methods := [.systematic]
     supporting := shortTerm.reading.supporting
     conclusion := "刑诉法第264条第二款与本款共同明确的看守所代执行范围，限有期徒刑且尚有余刑。"
     scopeNote := "否仅表示超出短刑门槛。其余刑种、无刑可执行或未核定时不作机关判断。" },
   fun fixed remaining =>
     match fixed, remaining with
     | .established, some s =>
       if s.months = 0 ∧ s.days = 0 then .undetermined else shortTerm.expected remaining
     | _, _ => .undetermined⟩

theorem detention_boundary (d : Fin 31) (f : FactStatus) :
    (detentionCentre.expected .established (some ⟨3,d⟩) = .established ↔ d = 0) ∧
    detentionCentre.expected f none = .undetermined ∧
    detentionCentre.expected f (some ⟨0,0⟩) = .undetermined := by
  cases f <;> simp [detentionCentre, shortTerm, withinMonths]

@[legal_source] def handover : LawSource.SourceText := ⟨⟨.registered "cn_04_022", "2026-04-30", 31, "2"⟩,
        "人民法院应当在判决、裁定生效后十日以内将人民检察院的起诉书副本或者自诉案件的自诉状复印件、判决书、裁定书、执行通知书、结案登记表送达公安机关，生效裁判中有财产性判项的，应当一并送达财产性判项实际执行情况的材料。公安机关应当自收到上述材料之日起一个月以内将该罪犯送交监狱执行刑罚。对交付执行时未被羁押的罪犯，公安机关应当依法先行将罪犯收押或者追捕归案。"⟩

/-- 法院送达公安机关。基本文书齐备与财产性判项材料分别核查。 -/
@[legal_model] def courtService :
    LegalModel (Option Nat → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := handover
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_09_001", "2018-10-26", 264, "1"⟩,
       "罪犯被交付执行刑罚的时候，应当由交付执行的人民法院在判决生效后十日以内将有关的法律文书送达公安机关、监狱或者其他执行机关。"⟩,
       .companionNorm, "判决生效起的交付通则，本款还明列裁定及具体送达路径。"⟩]
     conclusion := "判决或裁定生效后计至送达，十日含本数。有财产性判项时须一并送达实际执行材料。"
     scopeNote := "只判断本款法院送达材料和期限。"
     externalFacts := ["计入日数、基本文书齐备、有无财产性判项、相关材料是否一并送达。"] },
   fun elapsed basic property attached =>
     let timely := match elapsed with
       | none => FactStatus.undetermined
       | some d => .ofBool (decide (d ≤ 10))
     timely.and (basic.and (property.not.or attached))⟩

theorem service_limit (d : Nat) (basic property attached : FactStatus) :
    courtService.expected (some d) basic property attached = .established ↔
      d < 11 ∧ basic = .established ∧ (property = .negated ∨ attached = .established) := by
  by_cases h : d ≤ 10
  · have hd : d < 11 := by omega
    cases basic <;> cases property <;> cases attached <;>
      simp [courtService, h, hd, FactStatus.and, FactStatus.not, FactStatus.or, FactStatus.ofBool]
  · have hd : ¬ d < 11 := by omega
    simp [courtService, h, hd, FactStatus.and, FactStatus.ofBool]

/-- 限应送监者。收件后计时，未羁押时还须先行收押或追捕归案。 -/
@[legal_model] def transfer :
    LegalModel (Option Span → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := handover
     methods := [.literal]
     conclusion := "收件至送监不超过一个月，先行措施不能代替期限要求。"
     scopeNote := "已羁押、送监前已依法收押或已追捕归案分别取证。未推定追捕中止计时。" },
   fun elapsed held secured captured =>
     (withinMonths 1 elapsed).and (held.or (secured.or captured))⟩

theorem transfer_limit (m : Nat) (d : Fin 31) (s c : FactStatus) :
    transfer.expected (some ⟨m,d⟩) .negated s c = .established ↔
      (m = 0 ∨ (m = 1 ∧ d = 0)) ∧ (s = .established ∨ c = .established) := by
  by_cases h : m < 1 ∨ (m = 1 ∧ d = 0)
  · have hm : m = 0 ∨ (m = 1 ∧ d = 0) := by omega
    cases s <;> cases c <;> simp only [transfer, withinMonths, ite_eq_left h, hm, true_and] <;> decide
  · have hm : ¬ (m = 0 ∨ (m = 1 ∧ d = 0)) := by omega
    simp only [transfer, withinMonths, ite_eq_right h, hm, false_and]
    cases s <;> cases c <;> decide

/-- 归案在一个月届满后且送监不早于归案。按同一起点比较整月和余日，不换算成固定天数。 -/
theorem late_capture (a b : Span)
    (late : a.months > 1 ∨ (a.months = 1 ∧ a.days > 0))
    (order : b.months > a.months ∨ (b.months = a.months ∧ b.days ≥ a.days)) :
    transfer.expected (some b) .negated .negated .established = .negated := by
  have h : ¬ (b.months < 1 ∨ (b.months = 1 ∧ b.days = 0)) := by omega
  simp only [transfer, withinMonths, ite_eq_right h]
  rfl

theorem missing_clocks (p s c : FactStatus) :
    courtService.expected none .established p .established = .undetermined ∧
    transfer.expected none .established s c = .undetermined ∧
    shortTerm.expected none = .undetermined := by
  cases p <;> cases s <;> cases c <;> decide

/-! ## 交付时同时送达的文书和附加文书 -/

@[legal_model, legal_non_action] inductive Paper where
  | indictment | privateComplaint
  | judgment | ruling | executionNotice | closingForm
  | probationRevocation | paroleRevocation | admissionDecision
  deriving DecidableEq

@[legal_model] def charging : LegalModel (List Paper) :=
  ⟨{ source := ⟨⟨.registered "cn_04_022", "2026-04-30", 32, "1.1"⟩,
        "（一）人民检察院的起诉书副本或者自诉案件的自诉状复印件；"⟩
     methods := [.literal]
     conclusion := "分别对应公诉和自诉，依案件类型择一。"
     scopeNote := "只列控诉文书。" }, [.indictment, .privateComplaint]⟩

@[legal_model] def chargingTerms : LegalModel.EnumerationMapping charging :=
  { entries := [("起诉书副本", [.indictment]), ("自诉状复印件", [.privateComplaint])] }

@[legal_model] def courtPapers : LegalModel (List Paper) :=
  ⟨{ source := ⟨⟨.registered "cn_04_022", "2026-04-30", 32, "1.2"⟩,
        "（二）人民法院的判决书、裁定书、执行通知书、结案登记表。"⟩
     methods := [.literal]
     conclusion := "列明法院文书种类。"
     scopeNote := "具体案件中判决书、裁定书是否均适用另核。" },
   [.judgment, .ruling, .executionNotice, .closingForm]⟩

@[legal_model] def courtTerms : LegalModel.EnumerationMapping courtPapers :=
  { entries := [("判决书", [.judgment]), ("裁定书", [.ruling]),
                ("执行通知书", [.executionNotice]), ("结案登记表", [.closingForm])] }

@[legal_model] def additional : LegalModel (List Paper) :=
  ⟨{ source := ⟨⟨.registered "cn_04_022", "2026-04-30", 32, "2"⟩,
        "罪犯被撤销缓刑、假释或者被决定收监执行的，公安机关还应当将人民法院的撤销缓刑裁定书、撤销假释裁定书、收监执行决定书送达监狱。"⟩
     methods := [.literal]
     conclusion := "撤销缓刑、撤销假释、决定收监执行各自追加相应文书。"
     scopeNote := "仅核实际触发的情形，不能要求人人交齐三种。" },
   [.probationRevocation, .paroleRevocation, .admissionDecision]⟩

@[legal_model] def additionalTerms : LegalModel.EnumerationMapping additional :=
  { entries := [("撤销缓刑裁定书", [.probationRevocation]), ("撤销假释裁定书", [.paroleRevocation]),
                ("收监执行决定书", [.admissionDecision])] }

/-- 逐件核查。适用性由本案裁判及撤销、决定事实确定，送达按各款的时间要求核实。 -/
@[legal_model] def papers :
    LegalModel (FactStatus → (Paper → FactStatus) → (Paper → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_022", "2026-04-30", 32, "1"⟩,
        "罪犯被交付执行刑罚时，公安机关应当将下列法律文书同时送达监狱："⟩
     methods := [.literal, .systematic]
     supporting := [⟨charging.reading.source, .relatedProvision, "按案件类型选择。"⟩,
       ⟨courtPapers.reading.source, .relatedProvision, "逐件核实法院文书。"⟩,
       ⟨additional.reading.source, .relatedProvision, "追加适用的特别文书。"⟩]
     conclusion := "自诉状复印件与起诉书副本不能互代，执行通知书和结案登记表均须送达。"
     scopeNote := "核文书送达，不代替内容及人证相符审查。"
     externalFacts := ["是否自诉、判决书及裁定书与三类附加文书各自适用性、每件是否依法送达。"] },
   fun privateCase applies sent =>
     let charge := match privateCase with
       | .established => sent .privateComplaint
       | .negated => sent .indictment
       | .undetermined => if sent .privateComplaint = sent .indictment then sent .indictment
                          else .undetermined
     (courtPapers.expected ++ additional.expected).foldl (fun acc p =>
       let required := match p with
         | .executionNotice | .closingForm => FactStatus.established
         | _ => applies p
       acc.and (required.not.or (sent p))) charge⟩

theorem parole_paper (kind required : FactStatus) :
    papers.expected kind (fun p => if p = .paroleRevocation then required else .established)
      (fun p => if p = .paroleRevocation then .negated else .established) = required.not := by
  cases kind <;> cases required <;> decide

example : papers.expected .established (fun _ => .negated)
    (fun p => if p = .privateComplaint then .negated else .established) = .negated := by decide

-- 缺任一固定文书，即使没有任何附加情形也不能通过。
example : papers.expected .negated (fun _ => .negated)
    (fun p => if p = .executionNotice then .negated else .established) = .negated := by decide
example : papers.expected .negated (fun _ => .negated)
    (fun p => if p = .closingForm then .negated else .established) = .negated := by decide

/-- 初审分开输出不得收监、法院补正义务、风险不予收监。风险含人证不符等未穷尽事由。 -/
@[legal_model] structure Initial where
  barred : FactStatus
  repair : FactStatus
  refuse : FactStatus
  deriving DecidableEq

@[legal_model] def screening :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Initial) :=
  ⟨{ source := ⟨⟨.registered "cn_04_022", "2026-04-30", 32, "3"⟩,
        "监狱没有收到上述文件的，不得收监；上述文件不齐全或者记载有误的，作出生效裁判的人民法院应当及时补充齐全或者作出更正；对其中送交罪犯与法律文书不符、刑罚记载错误等原因可能导致错误收监的，不予收监。监狱不予收监的，应当出具书面说明并抄送人民检察院，人民检察院认为理由不成立，向监狱出具书面意见的，监狱应当收监。"⟩
     methods := [.literal]
     conclusion := "全未收到单列。已有来件时，缺件或记载错误须及时补正，可能错收另触发不予收监。"
     scopeNote := "缺件指收到部分文件。未收件却报告来件瑕疵或具体错收风险时，保留未决。"
     externalFacts := ["有无来件、部分缺件、记载有误、是否可能导致错收。"] },
   fun received partialMissing error risk =>
     match received with
     | .established => ⟨.negated, partialMissing.or error, risk⟩
     | .negated =>
       if [partialMissing, error, risk].contains .established then
         ⟨.undetermined, .undetermined, .undetermined⟩
       else ⟨.established, .undetermined, .undetermined⟩
     | .undetermined => ⟨.undetermined, .undetermined, .undetermined⟩⟩

theorem separate_grounds (missing error risk : FactStatus) :
    screening.expected .negated .negated .negated .negated =
      ⟨.established, .undetermined, .undetermined⟩ ∧
    ((screening.expected .established missing error risk).repair = .established ↔
      missing = .established ∨ error = .established) ∧
    (screening.expected .established .established error risk).refuse = risk ∧
    (screening.expected .negated .established error risk).barred = .undetermined := by
  cases missing <;> cases error <;> cases risk <;> decide

/-- 实际不予收监后的说明和抄送义务，以及检察意见触发的后续收监义务。 -/
@[legal_model] def review :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := screening.reading.source
     methods := [.literal]
     conclusion := "不予收监须出具书面说明并抄送检察院。检察院认为理由不成立且向监狱出具书面意见才触发本路径。"
     scopeNote := "核实际不予收监、理由被否定、已出具书面意见，不把初审风险当成已经作出的决定。" },
   fun refused rejected written =>
     (refused, if refused = .established then rejected.and written else .undetermined)⟩

theorem written_opinion (r j w : FactStatus) :
    (review.expected r j w).2 = .established ↔
      r = .established ∧ j = .established ∧ w = .established := by
  cases r <;> cases j <;> cases w <;> decide

/-- 第四款的积极依据与第三款初审阻却并列。冲突或未核实时不裁定最终结果。 -/
@[legal_model] def admission :
    LegalModel (Initial → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_022", "2026-04-30", 32, "4"⟩,
        "罪犯被交付执行刑罚，符合第一款、第二款规定，或者作出生效裁判的人民法院及时补充相关文件、作出更正的，应当予以收监。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨screening.reading.source, .relatedProvision, "复查当前材料的阻却事由。"⟩,
       ⟨papers.reading.source, .relatedProvision, "核前两款的文书要求。"⟩]
     conclusion := "符合前两款或法院已及时补齐、更正构成积极依据。并列报告该依据及当前能否据此确认应收监。"
     scopeNote := "用当前检查结果。仍有错误、缺件、阻却或证据不足时只保留积极依据，不抵销检察监督后果。" },
   fun now compliant corrected =>
     let basis := compliant.or corrected
     (basis, if now = ⟨.negated, .negated, .negated⟩ then basis else .undetermined)⟩

theorem correction_or_compliance (ok fixed : FactStatus) :
    (admission.expected (screening.expected .established .negated .negated .negated)
      ok fixed).2 = .established ↔ ok = .established ∨ fixed = .established := by
  cases ok <;> cases fixed <;> decide

theorem competing_signals (fixed : FactStatus) :
    admission.expected (screening.expected .established .negated .negated .established)
      .established fixed = (.established, .undetermined) := by
  cases fixed <;> decide

/-! ## 收监检查、送交主体与通知 -/

/-- 每件物品分别核没收、转交近亲属或监护人、监狱代管。 -/
@[legal_model] def belongings :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_022", "2026-04-30", 33, "1"⟩,
        "罪犯收监时，监狱应当严格对其人身和所携带的物品进行检查。违禁品依法予以没收；其他物品征得罪犯同意后转交其近亲属或者监护人，罪犯不同意转交或者无法转交的由监狱代为保管。"⟩
     methods := [.literal]
     conclusion := "违禁品依法没收。其他物品转交须同意且能转交，不同意或无法转交任一即代管。"
     scopeNote := "收监检查中逐件核查，不判断违禁品目录。"
     externalFacts := ["是否违禁、是否同意、能否转交法定对象。"] },
   fun banned consent feasible =>
     (banned, banned.not.and (consent.and feasible), banned.not.and (consent.not.or feasible.not))⟩

theorem custody_iff (b c f : FactStatus) :
    (belongings.expected b c f).2.2 = .established ↔
      b = .negated ∧ (c = .negated ∨ f = .negated) := by
  cases b <;> cases c <;> cases f <;> decide

/-- 收监时须严格检查人身与携带物。女犯另核女性人民警察检查。 -/
@[legal_model] def inspection :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_022", "2026-04-30", 33, "2"⟩,
        "女犯由女性人民警察检查。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨belongings.reading.source, .relatedProvision, "人身、所携物品均须检查。"⟩]
     conclusion := "女犯检查人员条件与检查范围并用。"
     scopeNote := "只核严格检查范围和女犯的人员条件，其他警察资格另核。" },
   fun female person items womanOfficer =>
     (person.and items).and (female.not.or womanOfficer)⟩

theorem female_inspection (p i w : FactStatus) :
    inspection.expected .established p i w = .established ↔
      p = .established ∧ i = .established ∧ w = .established := by
  cases p <;> cases i <;> cases w <;> decide

/-- 收监后体检查出伤残或严重疾病，分别核询问记录义务和书面建议权限。 -/
@[legal_model] def medical :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_022", "2026-04-30", 34, "1"⟩,
        "罪犯收监后，监狱应当对其进行身体检查，发现身体有伤残或者严重疾病的，应当询问情况，做好记录。经检查，对于具有暂予监外执行情形的，监狱可以提出书面建议，报省、自治区、直辖市监狱管理机关批准。"⟩
     methods := [.literal]
     conclusion := "发现伤残或严重疾病须询问并记录。另有暂予监外执行情形才可书面建议报省级监狱管理机关批准。"
     scopeNote := "限收监后已体检者，不判批准结果。"
     externalFacts := ["伤残、严重疾病、法定暂予监外执行情形分别核实。"] },
   fun disability illness eligible => (disability.or illness, eligible)⟩

theorem medical_separation (a b : FactStatus) :
    ((medical.expected a b .negated).1 = .established ↔ a = .established ∨ b = .established) ∧
    medical.expected .established b .undetermined = (.established, .undetermined) := by
  cases a <;> cases b <;> decide

/-- 法定分工与实际送交机关分别取证。仅对公安、国家安全两种机关核职权和送监条件。 -/
@[legal_model] def competentTransfer :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_022", "2026-04-30", 36, "1"⟩,
        "依法应当由国家安全机关负责送交监狱执行刑罚的罪犯，由国家安全机关依照本法第三十一条、第三十二条、第三十五条有关公安机关的规定送交监狱。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨handover, .relatedProvision, "送交期限和顺序。"⟩,
       ⟨papers.reading.source, .relatedProvision, "随送文书。"⟩]
     conclusion := "依法由国家安全机关负责时替代公安机关，期限、先行程序和随送文书仍须核查。"
     scopeNote := "仅核第31、32条所选条件。第35条档案另核。机关未核或不符不判履行。"
     externalFacts := ["依法应由国安负责、实际由国安送交（否指公安）、送交期限与顺序、随送文书。"] },
   fun assigned actual timing documents =>
     match assigned, actual with
     | .established, .established | .negated, .negated => timing.and documents
     | _, _ => .undetermined⟩

theorem substitution (a t p : FactStatus) :
    competentTransfer.expected a .established t p = .established ↔
      a = .established ∧ t = .established ∧ p = .established := by
  cases a <;> cases t <;> cases p <;> decide

/-- 从收监计至发出。分别返回改通知基层组织的条件、时限及去向与时限合并结果。 -/
@[legal_model] def notice :
    LegalModel (Option Nat → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_022", "2026-04-30", 37, "1"⟩,
        "罪犯收监后，监狱应当通知罪犯家属或者监护人。罪犯无家属、监护人或者无法通知其家属、监护人的，监狱应当通知罪犯户籍所在地或者居住地居民委员会、村民委员会。通知书应当自收监之日起五个工作日以内发出。"⟩
     methods := [.literal]
     conclusion := "没有家属及监护人或无法通知时转向法定基层组织。第五个工作日发出仍合限。"
     scopeNote := "收监后按实际发出核查，不以收到日替代。"
     externalFacts := ["计入工作日数、无家属及监护人、无法通知、向家属或监护人发出、向户籍地或居住地居委会或村委会发出。"] },
   fun elapsed absent unreachable primary localSent =>
     let alt := absent.or unreachable
     let timely := match elapsed with
       | none => FactStatus.undetermined
       | some n => .ofBool (decide (n ≤ 5))
     let target := match alt with
       | .negated => primary
       | .established => localSent
       | .undetermined => .undetermined
     match absent, primary with
     | .established, .established => (alt, timely, .undetermined)
     | _, _ => (alt, timely, timely.and target)⟩

theorem dispatch_limit (n : Nat) (a u dest : FactStatus) :
    (notice.expected (some n) a u .negated dest).2.2 = .established ↔
      n < 6 ∧ (a = .established ∨ u = .established) ∧ dest = .established := by
  by_cases h : n ≤ 5
  · have hn : n < 6 := by omega
    cases a <;> cases u <;> cases dest <;>
      simp [notice, h, hn, FactStatus.and, FactStatus.or, FactStatus.ofBool]
  · have hn : ¬ n < 6 := by omega
    cases a <;> simp [notice, h, hn, FactStatus.and, FactStatus.ofBool]

theorem notice_unknown (a u p l : FactStatus) :
    (notice.expected none a u p l).2.1 = .undetermined ∧
    (notice.expected (some 5) .negated .negated .established l).2.2 = .established ∧
    (notice.expected (some 6) a u p l).2.1 = .negated ∧
    (notice.expected (some 5) .established u .established l).2.2 = .undetermined := by
  cases a <;> cases p <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 申诉和控告、检举。规定期限由外部适用规范核实。 -/

/-- 收件后处理是否合限，处理结果须书面告知的对象分别列出。 -/
@[legal_model] structure Response where
  timely : FactStatus
  toPrison : FactStatus
  toPrisoner : FactStatus
  deriving DecidableEq

@[legal_model] def appeal : LegalModel (FactStatus → FactStatus → FactStatus → Response) :=
  ⟨{ source := ⟨⟨.registered "cn_04_022", "2026-04-30", 39, "1"⟩,
        "罪犯对生效的判决、裁定不服提出申诉的，人民检察院或者人民法院收到申诉材料后，应当在规定期限内作出处理，并按照规定将处理结果书面告知监狱和罪犯。"⟩
     methods := [.literal]
     conclusion := "对生效判决或裁定不服的申诉，检法收件后适用规定期限，处理结果书面告知监狱和罪犯。"
     scopeNote := "非本条申诉或不能确认有权机关收件时不评判履行。"
     externalFacts := ["是否该类申诉、检察院或法院是否收件、按适用规定从收件核算是否合限。"] },
   fun qualifies received timely =>
     if qualifies.and received = .established then ⟨timely, .established, .established⟩
     else ⟨.undetermined, .undetermined, .undetermined⟩⟩

theorem appeal_recipients (q r t : FactStatus) :
    appeal.expected q r t = ⟨t, .established, .established⟩ ↔
      q = .established ∧ r = .established := by
  cases q <;> cases r <;> cases t <;> decide

/-- 实名附加告知义务适用于两种处理路径。否仅表示本款未触发。 -/
@[legal_model] def namedNotice : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_022", "2026-04-30", 40, "2"⟩,
        "罪犯实名控告、检举的，处理机关还应当按照规定将处理结果书面告知罪犯。"⟩
     methods := [.literal]
     conclusion := "处理机关已核定时，实名触发向罪犯书面告知的附加义务。"
     scopeNote := "不由未实名推出禁止通知。" },
   fun competent named => if competent = .established then named else .undetermined⟩

/-- 内办与转送收件互斥。均成立、均否或路径未核时不推定适用任何一套期限。 -/
@[legal_model] def complaint :
    LegalModel (FactStatus → FactStatus → Option Span → FactStatus → FactStatus → Response) :=
  ⟨{ source := ⟨⟨.registered "cn_04_022", "2026-04-30", 40, "1"⟩,
        "罪犯提出的控告、检举，由监狱处理的，应当在三个月以内处理完毕；转送监察机关、人民检察院或者公安机关处理的，监察机关、人民检察院或者公安机关收到监狱转递的材料后，应当在规定期限内作出处理，并按照规定将处理结果书面告知监狱。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨namedNotice.reading.source, .relatedProvision, "实名附加告知。"⟩]
     conclusion := "监狱内办三个月以内处理完毕。监察机关、检察院或公安机关收到转送材料后按规定期限处理并书面告知监狱。"
     scopeNote := "每次核同一控告或检举。内办起点须另核，不推定为转送收件日。内办不判向自身告知。"
     externalFacts := ["监狱办理、法定转送机关收件、内办计入期间、转送后按规定是否合限、实名情况。"] },
   fun internal forwarded elapsed prescribed named =>
     match internal, forwarded with
     | .established, .negated =>
       ⟨withinMonths 3 elapsed, .undetermined, namedNotice.expected internal named⟩
     | .negated, .established =>
       ⟨prescribed, .established, namedNotice.expected forwarded named⟩
     | _, _ => ⟨.undetermined, .undetermined, .undetermined⟩⟩

theorem internal_limit (m : Nat) (d : Fin 31) (p n : FactStatus) :
    (complaint.expected .established .negated (some ⟨m,d⟩) p n).timely = .established ↔
      m ≤ 2 ∨ (m = 3 ∧ d = 0) := by
  simp [complaint, withinMonths]
  omega

theorem referral (s : Option Span) (p n : FactStatus) :
    complaint.expected .negated .established s p n = ⟨p, .established, n⟩ ∧
    complaint.expected .established .negated none p n = ⟨.undetermined, .undetermined, n⟩ ∧
    complaint.expected .established .established s p n =
      ⟨.undetermined, .undetermined, .undetermined⟩ := by
  exact ⟨rfl, rfl, rfl⟩

-- 相邻条款和分项容易误挂，按审查顺序核对实际模型的条、款、项。
example :
    let sources := [courtService.reading.source, shortTerm.reading.source, papers.reading.source,
      charging.reading.source, courtPapers.reading.source, additional.reading.source,
      screening.reading.source, admission.reading.source, belongings.reading.source,
      inspection.reading.source, medical.reading.source, competentTransfer.reading.source,
      notice.reading.source, appeal.reading.source, complaint.reading.source, namedNotice.reading.source]
    sources.map (fun s => (s.provision.article, s.provision.paragraph)) =
      [(31,"2"), (31,"3"), (32,"1"), (32,"1.1"), (32,"1.2"), (32,"2"), (32,"3"), (32,"4"),
       (33,"1"), (33,"2"), (34,"1"), (36,"1"), (37,"1"), (39,"1"), (40,"1"), (40,"2")] ∧
    (courtService.reading.supporting ++ shortTerm.reading.supporting).map
      (fun s => (s.source.provision.article, s.source.provision.paragraph)) =
      [(264,"1"), (264,"2")] := by decide

end CnLaw.Semantics.Administrative.Prison.Intake
