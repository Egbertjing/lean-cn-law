import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国中医药法》执业、用药与学术传承
2016-12-25 通过，2017-07-01 施行。第14、15条区分机构与个人，第23、28、31、32条
分别核对药材、饮片和制剂，第42条区分组织遴选和履行传承义务。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_6955e10a898d449b8b8adb3b0f25f25d.html

每次核对同一主体、对象和时点，单项证据不足或矛盾记未定。否定限于所问条件。
-/

namespace CnLaw.Semantics.TCM.Practice
open CnLaw CnLaw.Organization

@[legal_auxiliary "对单个命题的三值析取展开确证条件"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 第14条第2款明列的备案信息。 -/
@[legal_model, legal_non_action] inductive Detail where
  | name | address | scope | staffing
  deriving DecidableEq, Repr

@[legal_model] def details : LegalModel (List Detail) :=
  ⟨{ source := .inEdition ⟨"cn_04_063", "2017-07-01"⟩ 14 "2"
       "举办中医诊所的，将诊所的名称、地址、诊疗范围、人员配备情况等报所在地县级人民政府中医药主管部门备案后即可开展执业活动。"
     methods := [.literal]
     conclusion := "列出等字前的四项，不能据此认定材料齐备。"
     scopeNote := "仅核中医诊所首次备案明列信息。" },
   [.name, .address, .scope, .staffing]⟩

@[legal_model] def detailsMapping : LegalModel.EnumerationMapping details where
  entries := [("名称", [.name]), ("地址", [.address]), ("诊疗范围", [.scope]),
    ("人员配备情况", [.staffing])]

/-- 其他事项与主管机关受理备案的程序事实分开。程序事实只问执业前已办手续。 -/
@[legal_model] def clinicFiling :
    LegalModel ((Detail → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := details.reading.source
     methods := [.literal]
     conclusion := "四项和其他应报事项均已报送，还要在执业前向指定机关办备案手续。"
     scopeNote := "仅核符合备案制度适用范围的中医诊所。"
     externalFacts := ["各项报送、其他应报事项满足情况、所在地县级中医药主管部门备案手续。"] },
   fun reported rest prior =>
     (FactStatus.all (details.expected.map reported)).and (rest.and prior)⟩

theorem filing_iff (f : Detail → FactStatus) (r p : FactStatus) :
    clinicFiling.expected f r p = .established ↔
      (∀ d ∈ details.expected, f d = .established) ∧ r = .established ∧ p = .established := by
  simp [clinicFiling, FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff]

/-- 先确认中医医疗机构身份，再按是否适用中医诊所特别规定选取手续。 -/
@[legal_model] def opening :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_063", "2017-07-01"⟩ 14 "1"
       "举办中医医疗机构应当按照国家有关医疗机构管理的规定办理审批手续，并遵守医疗机构管理的有关规定。"
     methods := [.literal, .systematic]
     supporting := [⟨clinicFiling.reading.source, .relatedProvision, "中医诊所备案后执业的特别规定。"⟩]
     conclusion := "诊所特别规定适用时查备案，其余按国家有关规定核对审批。"
     scopeNote := "只核准入手续，不推断所有其他机构都必须取得同一种许可。"
     externalFacts := ["中医医疗机构身份、特别规定适用、按规定办理审批情况、诊所备案核验结果。"] },
   fun institution clinic approval filing =>
     match institution, clinic with
     | .established, .established => filing
     | .established, .negated => approval
     | _, _ => .undetermined⟩

theorem opening_routes (a f : FactStatus) :
    opening.expected .established .established a f = f ∧
    opening.expected .established .negated a f = a ∧
    opening.expected .established .undetermined a f = .undetermined ∧
    opening.expected .negated .established a f = .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl⟩

example : opening.expected .established .established .established
    (clinicFiling.expected (fun _ => .established) .established .negated) = .negated := by decide

/-- 第15条第2款，两类经历可并存。 -/
@[legal_model, legal_non_action] inductive Background where
  | apprenticeship | experience
  deriving DecidableEq, Repr

@[legal_model] def backgrounds : LegalModel (List Background) :=
  ⟨{ source := .inEdition ⟨"cn_04_063", "2017-07-01"⟩ 15 "2"
       "以师承方式学习中医或者经多年实践"
     methods := [.literal]
     conclusion := "或者连接两类经历，确有专长是共同条件。"
     scopeNote := "限本款考核路径，不规定年限。" },
   [.apprenticeship, .experience]⟩

@[legal_model] def backgroundMapping : LegalModel.EnumerationMapping backgrounds where
  entries := [("以师承方式学习中医", [.apprenticeship]), ("经多年实践", [.experience])]

/-- 有效推荐按不同中医医师计数。考核输入指推荐程序之后由法定机关组织的考核结果。 -/
@[legal_model] def qualification :
    LegalModel ((Background → FactStatus) → FactStatus → Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_063", "2017-07-01"⟩ 15 "2"
       "以师承方式学习中医或者经多年实践，医术确有专长的人员，由至少两名中医医师推荐，经省、自治区、直辖市人民政府中医药主管部门组织实践技能和效果考核合格后，即可取得中医医师资格"
     methods := [.literal]
     conclusion := "至少包括恰好两人。两种经历均须确有专长、推荐达标且考核合格。"
     scopeNote := "只判断本款可取得资格的明文条件，不判断证书实际颁发。"
     externalFacts := ["经历、专长、有效推荐人数、省级中医药主管部门组织的实践技能和效果考核合格。"] },
   fun history expertise count passed =>
     let enough := match count with
       | none => FactStatus.undetermined
       | some n => FactStatus.ofBool (decide (2 ≤ n))
     ((history .apprenticeship).or (history .experience)).and
       (expertise.and (enough.and passed))⟩

theorem qualification_iff (h : Background → FactStatus) (e p : FactStatus) (n : Nat) :
    qualification.expected h e (some n) p = .established ↔
      (h .apprenticeship = .established ∨ h .experience = .established) ∧
      e = .established ∧ 2 ≤ n ∧ p = .established := by
  simp only [qualification, FactStatus.and_eq_established_iff, either]
  by_cases hn : 2 ≤ n <;> simp [hn, FactStatus.ofBool]

theorem recommendation_edges (h : Background → FactStatus)
    (ok : h .apprenticeship = .established ∨ h .experience = .established) :
    let check := fun n => qualification.expected h .established n .established
    check (some 0) = .negated ∧ check (some 1) = .negated ∧
    check (some 2) = .established ∧ check (some 3) = .established ∧
    check none = .undetermined := by
  have hh := (either _ _).mpr ok
  simp only [qualification, hh]
  decide

theorem missing_count (h : Background → FactStatus) (e p : FactStatus) :
    qualification.expected h e none p = .undetermined ↔
      (h .apprenticeship ≠ .negated ∨ h .experience ≠ .negated) ∧
      e ≠ .negated ∧ p ≠ .negated := by
  simp only [qualification]
  cases h .apprenticeship <;> cases h .experience <;> cases e <;> cases p <;> decide

/-- 个人开业和机构内执业适用同一注册范围限制。 -/
@[legal_model, legal_non_action] inductive Setting where
  | individual | institution
  deriving DecidableEq, Repr

@[legal_model] def settings : LegalModel (List Setting) :=
  ⟨{ source := .inEdition ⟨"cn_04_063", "2017-07-01"⟩ 15 "2"
       "按照考核内容进行执业注册后，即可在注册的执业范围内，以个人开业的方式或者在医疗机构内从事中医医疗活动。"
     methods := [.literal]
     conclusion := "两种执业场合均在注册范围限制之内。"
     scopeNote := "仅列本款明示场合。" },
   [.individual, .institution]⟩

@[legal_model] def settingMapping : LegalModel.EnumerationMapping settings where
  entries := [("以个人开业的方式", [.individual]), ("在医疗机构内", [.institution])]

/-- 按拟执业场合核对该活动是否在注册范围内。注册已确认却否认取得资格时待核。 -/
@[legal_model] def practice :
    LegalModel (FactStatus → FactStatus → (Setting → FactStatus) → Setting → FactStatus) :=
  ⟨{ source := settings.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨qualification.reading.source, .relatedProvision, "前段的资格取得路径。"⟩]
     conclusion := "须已取得本款资格、随后按考核内容注册且活动在注册范围内。"
     scopeNote := "仅查个人执业依据，不代替机构手续。"
     externalFacts := ["实际取得资格、按考核内容注册、各场合拟从事活动与注册范围相符。"] },
   fun obtained registered withinScope site =>
     match obtained, registered with
     | .negated, .established => .undetermined
     | _, _ => obtained.and (registered.and (withinScope site))⟩

theorem practice_iff (q r : FactStatus) (w : Setting → FactStatus) (s : Setting) :
    practice.expected q r w s = .established ↔
      q = .established ∧ r = .established ∧ w s = .established := by
  cases q <;> cases r <;> cases hs : w s <;> simp [practice, hs, FactStatus.and]

theorem registration_limits (w : Setting → FactStatus) (s : Setting) :
    practice.expected .established .negated w s = .negated ∧
    practice.expected .negated .established w s = .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 第23条。品质和疗效均以其他地区同种中药材为比较对象。 -/
@[legal_model] structure Herb where
  selectedByLongClinicalUse : FactStatus
  specificOrigin : FactStatus
  betterQuality : FactStatus
  betterEfficacy : FactStatus
  stableQuality : FactStatus
  wellKnown : FactStatus

@[legal_model] def authenticOrigin : LegalModel (Herb → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_063", "2017-07-01"⟩ 23 "2"
       "前款所称道地中药材，是指经过中医临床长期应用优选出来的，产在特定地域，与其他地区所产同种中药材相比，品质和疗效更好，且质量稳定，具有较高知名度的中药材。"
     methods := [.literal]
     conclusion := "地域只是一个要件。品质和疗效都要更好，质量稳定和知名度另查。"
     scopeNote := "只核本法道地中药材定义，不推定地理标志权利。"
     externalFacts := ["临床长期应用优选、产地、同种跨地区比较、质量稳定性与知名度。"] },
   fun h => (h.selectedByLongClinicalUse.and h.specificOrigin).and
     ((h.betterQuality.and h.betterEfficacy).and (h.stableQuality.and h.wellKnown))⟩

theorem origin_iff (h : Herb) :
    authenticOrigin.expected h = .established ↔
      (h.selectedByLongClinicalUse = .established ∧ h.specificOrigin = .established) ∧
      (h.betterQuality = .established ∧ h.betterEfficacy = .established) ∧
      h.stableQuality = .established ∧ h.wellKnown = .established := by
  simp only [authenticOrigin, FactStatus.and_eq_established_iff]

example : authenticOrigin.expected
    ⟨.established, .established, .established, .undetermined, .established, .established⟩ =
      .undetermined := by decide

/-- 第28条第1款首句只问院内炮制、使用的实体依据。 -/
@[legal_model] def inHouse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_063", "2017-07-01"⟩ 28 "1"
       "对市场上没有供应的中药饮片，医疗机构可以根据本医疗机构医师处方的需要，在本医疗机构内炮制、使用。"
     methods := [.literal]
     conclusion := "市场无供应、本机构医师处方需要和院内范围须同时满足。"
     scopeNote := "只核医疗机构的本句依据，不评价备案、质量或安全。"
     externalFacts := ["医疗机构身份、市场有供应、本机构处方需要、在本机构内。"] },
   fun medical supplied need inside =>
     if medical = .established then supplied.not.and (need.and inside) else .undetermined⟩

theorem in_house_iff (m s n i : FactStatus) :
    inHouse.expected m s n i = .established ↔
      m = .established ∧ s = .negated ∧ n = .established ∧ i = .established := by
  cases m <;> cases s <;> simp [inHouse, FactStatus.not, FactStatus.and_eq_established_iff]

/-- 主体确认后，先查是否发生炮制，独立于受理机关能否确定。 -/
@[legal_model] def filingDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_063", "2017-07-01"⟩ 28 "1"
       "医疗机构炮制中药饮片，应当向所在地设区的市级人民政府药品监督管理部门备案。"
     methods := [.literal]
     conclusion := "医疗机构炮制饮片触发备案义务，不以市场供应为条件。"
     scopeNote := "只查本句的义务触发事实，主体不符时未定。"
     externalFacts := ["医疗机构身份、实际炮制。"] },
   fun medical processed => if medical = .established then processed else .undetermined⟩

/-- 仅核实际炮制的医疗机构是否缺备案。无可确认的受理机关时，履行情况单独待核。 -/
@[legal_model] def filingOmission :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := filingDuty.reading.source
     methods := [.literal]
     conclusion := "炮制即负备案义务，不能用市场无供应抵销。向何机关备案须可核定。"
     scopeNote := "不从区划推定替代机关，不判定处罚或备案期限。"
     externalFacts := ["医疗机构、实际炮制、所在地设区的市级药监受理机关可确定、截至核验时已办手续。"] },
   fun medical processed authority filed =>
     if filingDuty.expected medical processed = .established ∧ authority = .established
     then filed.not else .undetermined⟩

theorem omission_iff (m p a f : FactStatus) :
    filingOmission.expected m p a f = .established ↔
      (m = .established ∧ p = .established ∧ a = .established) ∧ f = .negated := by
  cases m <;> cases p <;> cases a <;> cases f <;> decide

theorem permission_and_omission (a : FactStatus) :
    inHouse.expected .established .negated .established .established = .established ∧
    filingDuty.expected .established .established = .established ∧
    filingOmission.expected .established .established a .negated =
      (if a = .established then .established else .undetermined) := by
  cases a <;> decide

@[legal_model] def reprocessing : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_063", "2017-07-01"⟩ 28 "2"
       "根据临床用药需要，医疗机构可以凭本医疗机构医师的处方对中药饮片进行再加工。"
     methods := [.literal]
     conclusion := "再加工据临床需要和本机构医师处方判断，本款没有市场无供应限制。"
     scopeNote := "不认定再加工是否同时构成炮制。"
     externalFacts := ["医疗机构身份、临床用药需要、本机构医师处方。"] },
   fun medical clinical prescription =>
     if medical = .established then clinical.and prescription else .undetermined⟩

theorem supplied_reprocessing (n i : FactStatus) :
    inHouse.expected .established .established n i = .negated ∧
    reprocessing.expected .established .established .established = .established := by
  exact ⟨rfl, rfl⟩

/-- 第31条第2款。每个取值同时指定实际配制主体和所核许可证。 -/
@[legal_model, legal_non_action] inductive Maker where
  | selfWithPreparationPermit
  | producerWithProductionPermit
  | otherWithPreparationPermit
  deriving DecidableEq, Repr

@[legal_model] def makers : LegalModel (List Maker) :=
  ⟨{ source := .inEdition ⟨"cn_04_063", "2017-07-01"⟩ 31 "2"
       "医疗机构配制中药制剂，应当依照《中华人民共和国药品管理法》的规定取得医疗机构制剂许可证，或者委托取得药品生产许可证的药品生产企业、取得医疗机构制剂许可证的其他医疗机构配制中药制剂。"
     methods := [.literal]
     conclusion := "自行配制查本机构制剂许可证，委托时按受托主体核对应证照。"
     scopeNote := "枚举对应关系，不推定证照已取得。" },
   [.selfWithPreparationPermit, .producerWithProductionPermit, .otherWithPreparationPermit]⟩

@[legal_model] def makerMapping : LegalModel.EnumerationMapping makers where
  entries := [("取得医疗机构制剂许可证", [.selfWithPreparationPermit]),
    ("取得药品生产许可证的药品生产企业", [.producerWithProductionPermit]),
    ("取得医疗机构制剂许可证的其他医疗机构", [.otherWithPreparationPermit])]

/-- 由实际配制人选择所核证照。委托备案向委托方所在地省级药监部门办理。 -/
@[legal_model] def preparation :
    LegalModel (FactStatus → Option Maker → (Maker → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_063", "2017-07-01"⟩ 31 "2"
       "委托配制中药制剂，应当向委托方所在地省、自治区、直辖市人民政府药品监督管理部门备案。"
     methods := [.literal, .systematic]
     supporting := [⟨makers.reading.source, .relatedProvision, "自行配制和委托配制的许可证要求。"⟩]
     conclusion := "委托方自己的许可证不能替代受托方证照，委托另须备案。"
     scopeNote := "只核本款两项要求。主体不符、身份冲突或配制人无法归类时未定。"
     externalFacts := ["医疗机构身份、实际配制主体、各主体对应证照、委托备案。"] },
   fun medical maker permits filed =>
     match medical, maker with
     | .established, some m =>
       match m with
       | .selfWithPreparationPermit => permits m
       | _ => (permits m).and filed
     | _, _ => .undetermined⟩

theorem preparation_routes (p : Maker → FactStatus) (f : FactStatus) :
    let check := fun m => preparation.expected .established (some m) p f
    check .selfWithPreparationPermit = p .selfWithPreparationPermit ∧
    (check .producerWithProductionPermit = .established ↔
      p .producerWithProductionPermit = .established ∧ f = .established) ∧
    (check .otherWithPreparationPermit = .established ↔
      p .otherWithPreparationPermit = .established ∧ f = .established) := by
  exact ⟨rfl, FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_established_iff _ _⟩

theorem unclear_maker (i f : FactStatus) (p : Maker → FactStatus) :
    preparation.expected i none p f = .undetermined := by cases i <;> rfl

/-- 第32条第1款。只核品种手续。不能从工艺不明推定适用例外。 -/
@[legal_model] def variety :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_063", "2017-07-01"⟩ 32 "1"
       "医疗机构配制的中药制剂品种，应当依法取得制剂批准文号。但是，仅应用传统工艺配制的中药制剂品种，向医疗机构所在地省、自治区、直辖市人民政府药品监督管理部门备案后即可配制，不需要取得制剂批准文号。"
     methods := [.literal]
     conclusion := "仅用传统工艺查配制前品种备案，其他品种查批准文号。"
     scopeNote := "只比较本条的两条路径，不判断既有批准文号过渡效力或配制主体手续。"
     externalFacts := ["医疗机构身份、是否仅用传统工艺、向机构所在地省级药监部门事先备案、取得批准文号。"] },
   fun medical traditional filed approved =>
     match medical, traditional with
     | .established, .established => filed
     | .established, .negated => approved
     | _, _ => .undetermined⟩

theorem variety_routes (f a : FactStatus) :
    variety.expected .established .established f a = f ∧
    variety.expected .established .negated f a = a ∧
    variety.expected .established .undetermined f a = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-- 即使传统工艺品种已备案，委托备案仍可能欠缺。 -/
theorem distinct_filings (p : Maker → FactStatus) (a : FactStatus) :
    variety.expected .established .established .established a = .established ∧
    preparation.expected .established (some .producerWithProductionPermit) p .negated =
      .negated := by
  cases hp : p .producerWithProductionPermit <;> simp [variety, preparation, hp, FactStatus.and]

/-- 第42条。重要学术价值限定遴选对象，机关权限和地域须另核。 -/
@[legal_model] def selection :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_063", "2017-07-01"⟩ 42 "1"
       "对具有重要学术价值的中医药理论和技术方法，省级以上人民政府中医药主管部门应当组织遴选本行政区域内的中医药学术传承项目和传承人，并为传承活动提供必要的条件。"
     methods := [.literal]
     conclusion := "省级以上中医药主管部门对本行政区域内有重要学术价值的对象负组织遴选和提供条件之责。"
     scopeNote := "不据此认定特定个人入选。"
     externalFacts := ["省级以上人民政府中医药主管部门身份、本行政区域、重要学术价值。"] },
   fun competent localSubject valuable =>
     if competent = .established then localSubject.and valuable else .undetermined⟩

theorem selection_iff (c l v : FactStatus) :
    selection.expected c l v = .established ↔
      c = .established ∧ l = .established ∧ v = .established := by
  cases c <;> simp [selection, FactStatus.and_eq_established_iff]

/-- 核对传承人的履行情况，另列非遗代表性项目转致是否触发。 -/
@[legal_model] structure Transmission where
  successorTraining : FactStatus
  activities : FactStatus
  collected : FactStatus
  organized : FactStatus
  preserved : FactStatus

@[legal_model] def duties :
    LegalModel (FactStatus → Transmission → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_063", "2017-07-01"⟩ 42 "1"
       "传承人应当开展传承活动，培养后继人才，收集整理并妥善保存相关的学术资料。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_04_063", "2017-07-01"⟩ 42 "1"
       "属于非物质文化遗产代表性项目的，依照《中华人民共和国非物质文化遗产法》的有关规定开展传承活动。", .relatedProvision, "非遗代表性项目的传承活动另有转致。"⟩]
     conclusion := "传承、育人、资料收集整理和妥善保存均须履行，转致另查。"
     scopeNote := "第二项只问项目属性是否触发转致，不核非遗法履行。"
     externalFacts := ["传承人身份、各项履行、非物质文化遗产代表性项目身份。"] },
   fun bearer t heritage =>
     (if bearer = .established then
        (t.activities.and t.successorTraining).and (t.collected.and (t.organized.and t.preserved))
      else .undetermined, heritage)⟩

theorem duties_iff (b h : FactStatus) (t : Transmission) :
    (duties.expected b t h).1 = .established ↔ b = .established ∧
      (t.activities = .established ∧ t.successorTraining = .established) ∧
      t.collected = .established ∧ t.organized = .established ∧ t.preserved = .established := by
  cases b <;> simp [duties, FactStatus.and_eq_established_iff]

theorem referral_independent (t : Transmission) (h : FactStatus) :
    duties.expected .undetermined t h = (.undetermined, h) := by rfl

-- 按官方正文顺序核查各项主要依据的款次，防止计算未变而条款错移。
example :
    [opening.reading.source, details.reading.source, clinicFiling.reading.source,
     backgrounds.reading.source, qualification.reading.source, settings.reading.source,
     practice.reading.source, authenticOrigin.reading.source, inHouse.reading.source,
     filingDuty.reading.source, filingOmission.reading.source, reprocessing.reading.source,
     makers.reading.source, preparation.reading.source, variety.reading.source,
     selection.reading.source, duties.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(14, "1"), (14, "2"), (14, "2"), (15, "2"), (15, "2"), (15, "2"), (15, "2"),
     (23, "2"), (28, "1"), (28, "1"), (28, "1"), (28, "2"), (31, "2"), (31, "2"),
     (32, "1"), (42, "1"), (42, "1")] := by rfl

example : duties.reading.supporting.map
    (fun s => (s.source.provision.article, s.source.provision.paragraph)) = [(42, "1")] := by rfl

end CnLaw.Semantics.TCM.Practice
