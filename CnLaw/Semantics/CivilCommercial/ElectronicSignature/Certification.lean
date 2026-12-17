import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国电子签名法》电子认证服务的许可与业务承接
2019-04-23 修正施行。https://www.miit.gov.cn/zwgk/zcwj/flfg/art/2022/art_4ed0e4a46946479c90a9e0f2c76a11ef.html

第17条先查提供服务的必要条件，第18条另查申请、决定程序和决定后的手续。
第23条分别查通知、报告与承接。天数是外部核定的计期结果，不输入公历日期。
待查或相互冲突的单项证据填未定。各判断只回答本项问题，不判许可效力或处罚。
-/

namespace CnLaw.Semantics.ElectronicSignature.Certification
open CnLaw CnLaw.Organization

/-- 第17条六组条件。最后一组须查适用的法律、行政法规。 -/
@[legal_model, legal_non_action] inductive Requirement where
  | enterprise | staff | resources | security | cryptoDocument | additional
  deriving DecidableEq, Repr

@[legal_model] def requirements : LegalModel (List Requirement) :=
  ⟨{ source := ⟨⟨.registered "cn_03_019", "2019-04-23", 17, "1"⟩,
       "提供电子认证服务，应当具备下列条件："⟩
     supporting := [
       ⟨⟨⟨.registered "cn_03_019", "2019-04-23", 17, "1.1"⟩, "（一）取得企业法人资格；"⟩,
         .relatedProvision, "身份要求。"⟩,
       ⟨⟨⟨.registered "cn_03_019", "2019-04-23", 17, "1.2"⟩, "（二）具有与提供电子认证服务相适应的专业技术人员和管理人员；"⟩,
         .relatedProvision, "人员要求。"⟩,
       ⟨⟨⟨.registered "cn_03_019", "2019-04-23", 17, "1.3"⟩, "（三）具有与提供电子认证服务相适应的资金和经营场所；"⟩,
         .relatedProvision, "资金及场所要求。"⟩,
       ⟨⟨⟨.registered "cn_03_019", "2019-04-23", 17, "1.4"⟩, "（四）具有符合国家安全标准的技术和设备；"⟩,
         .relatedProvision, "技术及设备要求。"⟩,
       ⟨⟨⟨.registered "cn_03_019", "2019-04-23", 17, "1.5"⟩, "（五）具有国家密码管理机构同意使用密码的证明文件；"⟩,
         .relatedProvision, "密码证明要求。"⟩,
       ⟨⟨⟨.registered "cn_03_019", "2019-04-23", 17, "1.6"⟩, "（六）法律、行政法规规定的其他条件。"⟩,
         .relatedProvision, "其他法定条件要求。"⟩]
     methods := [.literal]
     conclusion := "六项累积，其他条件只按法律、行政法规认定。"
     scopeNote := "列出审查项目，不给适应性自定人数或资金下限。" },
   [.enterprise, .staff, .resources, .security, .cryptoDocument, .additional]⟩

@[legal_model] def requirementTerms : LegalModel.EnumerationMapping requirements where
  entries := [
    ("取得企业法人资格", [.enterprise]),
    ("具有与提供电子认证服务相适应的专业技术人员和管理人员", [.staff]),
    ("具有与提供电子认证服务相适应的资金和经营场所", [.resources]),
    ("具有符合国家安全标准的技术和设备", [.security]),
    ("具有国家密码管理机构同意使用密码的证明文件", [.cryptoDocument]),
    ("法律、行政法规规定的其他条件", [.additional])]

/-- 人员、资源与安全条件每组分别核定两项。其他条件经核实无额外要求时为成立。 -/
@[legal_model] structure Qualifications where
  enterprise : FactStatus
  technicians : FactStatus
  managers : FactStatus
  funds : FactStatus
  premises : FactStatus
  technology : FactStatus
  equipment : FactStatus
  cryptoDocument : FactStatus
  additional : FactStatus

@[legal_model] def qualified : LegalModel (Qualifications → FactStatus) :=
  ⟨{ requirements.reading with
     conclusion := "各组均须成立，人员、资金与场所、技术与设备各自不得缺项。"
     scopeNote := "只判断第17条条件，不从具备条件推出已获许可。"
     externalFacts := ["企业法人资格、人员和资源适应性、技术设备符合国家安全标准、密码证明及其他条件。"] },
   fun q => FactStatus.all (requirements.expected.map fun
     | .enterprise => q.enterprise
     | .staff => q.technicians.and q.managers
     | .resources => q.funds.and q.premises
     | .security => q.technology.and q.equipment
     | .cryptoDocument => q.cryptoDocument
     | .additional => q.additional)⟩

theorem qualified_iff (q : Qualifications) :
    qualified.expected q = .established ↔
      q.enterprise = .established ∧ q.technicians = .established ∧ q.managers = .established ∧
      q.funds = .established ∧ q.premises = .established ∧ q.technology = .established ∧
      q.equipment = .established ∧ q.cryptoDocument = .established ∧ q.additional = .established := by
  simp [qualified, requirements, FactStatus.all, FactStatus.and_eq_established_iff, and_assoc]

/-- 第18条第1款首句。实质条件和申请手续并列，证明材料的提交不能替代实际具备条件。 -/
@[legal_model] def application :
    LegalModel (Qualifications → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_019", "2019-04-23", 18, "1"⟩,
       "从事电子认证服务，应当向国务院信息产业主管部门提出申请，并提交符合本法第十七条规定条件的相关材料。"⟩
     supporting := [⟨qualified.reading.source, .relatedProvision, "条件由第17条各项共同确定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "向法定机关申请并提交相关材料，两项都要查。另列实质条件核验结果。"
     scopeNote := "同一申请人，未核定材料真实性时不推定资格。"
     externalFacts := ["是否向指定主管部门提出申请、是否提交相关材料。"] },
   fun q filed materials => (qualified.expected q, filed.and materials)⟩

theorem filing_iff (q : Qualifications) (f m : FactStatus) :
    (application.expected q f m).2 = .established ↔
      f = .established ∧ m = .established := by
  exact FactStatus.and_eq_established_iff f m

theorem filing_without_verified_conditions (other : FactStatus) (m : FactStatus) :
    application.expected ⟨.established, .established, .established, .established,
      .established, .established, .established, .established, other⟩ .established m =
      (other, m) := by
  cases other <;> cases m <;> decide

/-- 对已经作出的同一决定，分别核对有权机关、决定前已依法审查和已征求有关部门意见。
日数从接到申请起算。缺少计期依据或决定早于接件时，不能判断程序合规。 -/
@[legal_model] def decision :
    LegalModel (FactStatus → FactStatus → FactStatus → Option Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_019", "2019-04-23", 18, "1"⟩,
       "国务院信息产业主管部门接到申请后经依法审查，征求国务院商务主管部门等有关部门的意见后，自接到申请之日起四十五日内作出许可或者不予许可的决定。"⟩
     methods := [.literal]
     conclusion := "两类决定同受期限与事前程序限制。日内包含第45日。"
     scopeNote := "仅核定主管部门所作决定。主体不符或时序倒置转复核。"
     assumptions := ["输入为依法计入期限的经过日数，同日可为零。不自行换算工作日、扣除期间或顺延。"]
     externalFacts := ["决定主体、审查与征求意见在决定前完成的事实、从接件到决定的计期。"] },
   fun competent reviewed consulted elapsed =>
     match competent, elapsed with
     | .established, some d =>
       if d < 0 then .undetermined
       else if d ≤ 45 then reviewed.and consulted else .negated
     | _, _ => .undetermined⟩

theorem decision_iff (a r c : FactStatus) (days : Option Int) :
    decision.expected a r c days = .established ↔
      a = .established ∧ r = .established ∧ c = .established ∧
      ∃ d, days = some d ∧ 0 ≤ d ∧ d ≤ 45 := by
  cases a <;> cases days <;> simp [decision]
  split
  · simp_all; omega
  · split <;> simp_all [FactStatus.and_eq_established_iff]

theorem decision_limits (r c : FactStatus) :
    decision.expected .established r c (some 0) = r.and c ∧
    decision.expected .established r c (some 44) = r.and c ∧
    decision.expected .established r c (some 45) = r.and c ∧
    decision.expected .established r c (some 46) = .negated := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem decision_pending (a r c : FactStatus) (d : Int) (h : d < 0) :
    decision.expected a r c none = .undetermined ∧
    decision.expected a r c (some d) = .undetermined ∧
    decision.expected .negated r c (some (-d)) = .undetermined := by
  cases a <;> simp [decision, h]

/-- 对主管部门的决定，按是否许可选择后续义务。决定内容未核定时不选支。 -/
@[legal_model] def followUp :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_019", "2019-04-23", 18, "1"⟩,
       "予以许可的，颁发电子认证许可证书；不予许可的，应当书面通知申请人并告知理由。"⟩
     methods := [.literal]
     conclusion := "许可查发证，不许可同时查书面通知及告知理由。"
     scopeNote := "只核对相应手续，不能据此断定决定合法。"
     externalFacts := ["许可与否、发证、书面通知申请人、告知理由。"] },
   fun granted issued written reasons =>
     match granted with
     | .established => issued
     | .negated => written.and reasons
     | .undetermined => .undetermined⟩

theorem refusal_needs_both (i w r : FactStatus) :
    (followUp.expected .negated i w r = .established ↔ w = .established ∧ r = .established) ∧
    followUp.expected .established i w r = i ∧
    followUp.expected .undetermined i w r = .undetermined := by
  exact ⟨FactStatus.and_eq_established_iff w r, rfl, rfl⟩

/-- 提前日数为计划日减实际履行日。等于门槛时保留含当日与严格在前两种试算。
输入未定表示尚未选择读法。缺少履行时间不等于已经逾期。 -/
@[legal_auxiliary "对可缺失的有符号差值作三向比较，相等时的值与阈值均由调用方提供"]
private def compareLead (threshold : Int) (onEqual : FactStatus) : Option Int → FactStatus
  | none => .undetermined
  | some days => if days < threshold then .negated else if threshold < days then .established else onEqual

/-- 第一项输入核定同一提供者拟暂停或终止服务这一适用前提。 -/
@[legal_model] def notice : LegalModel (FactStatus → FactStatus → Option Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_019", "2019-04-23", 23, "1"⟩,
       "电子认证服务提供者拟暂停或者终止电子认证服务的，应当在暂停或者终止服务九十日前，就业务承接及其他有关事项通知有关各方。"⟩
     methods := [.literal]
     conclusion := "查向有关各方完成通知的提前量，恰为90日时由端点读法决定。"
     scopeNote := "只查通知及时性。无适用计划或主体未核实不判断是否及时。"
     externalFacts := ["适用主体及计划、就业务承接及其他有关事项完成通知的提前日数。"] },
   fun planned endpoint days =>
     if planned = .established then compareLead 90 endpoint days else .undetermined⟩

/-- 报告及时性与承接协商、安排分别核对，不把主管部门报告等同于通知各方。 -/
@[legal_model] def report :
    LegalModel (FactStatus → FactStatus → Option Int → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_019", "2019-04-23", 23, "2"⟩,
       "电子认证服务提供者拟暂停或者终止电子认证服务的，应当在暂停或者终止服务六十日前向国务院信息产业主管部门报告，并与其他电子认证服务提供者就业务承接进行协商，作出妥善安排。"⟩
     methods := [.literal]
     conclusion := "报告提前量恰为60日时按端点读法分列。另查协商及妥善安排。"
     scopeNote := "只查拟暂停或终止服务的提供者。不判协商及安排的完成期限。"
     externalFacts := ["适用主体及计划、向指定部门报告的提前日数、与其他提供者协商、妥善安排。"] },
   fun planned endpoint days negotiated arranged =>
     if planned = .established then (compareLead 60 endpoint days, negotiated.and arranged)
     else (.undetermined, .undetermined)⟩

/-- 同一计划日、同一天完成两种手续时，联查两项时间要求。两种候选均未经采纳。 -/
@[legal_model] def jointReadings :
    LegalModel (Interpretation.Candidate Int × Interpretation.Candidate Int) :=
  ⟨{ source := notice.reading.source
     supporting := [⟨report.reading.source, .relatedProvision, "报告有独立的提前量。"⟩]
     methods := [.literal]
     conclusion := "以提前量达到指定天数和严格超过指定天数分别检验两项均及时。"
     scopeNote := "只作同日履行的敏感性检验，两种试算均待复核。" },
   ({ id := "lead-inclusive"
      provisionId := "cn_03_019:2019-04-23:23.1"
      methods := [.literal]
      basis := { kind := .statutoryText, sourceTitle := "电子签名法第23条第1、2款", scopeNote := "按最小提前量理解。" }
      status := .unverified
      applies := fun _ => True
      holds := fun d => notice.expected .established .established (some d) = .established ∧
        (report.expected .established .established (some d) .undetermined .undetermined).1 = .established },
    { id := "lead-exclusive"
      provisionId := "cn_03_019:2019-04-23:23.1"
      methods := [.literal]
      basis := { kind := .statutoryText, sourceTitle := "电子签名法第23条第1、2款", scopeNote := "按严格早于倒推日理解。" }
      status := .unverified
      applies := fun _ => True
      holds := fun d => notice.expected .established .negated (some d) = .established ∧
        (report.expected .established .negated (some d) .undetermined .undetermined).1 = .established })⟩

theorem joint_difference_iff (d : Int) :
    (jointReadings.expected.1.holds d ∧ ¬ jointReadings.expected.2.holds d) ↔ d = 90 := by
  simp [jointReadings, notice, report, compareLead]
  grind

theorem notice_limits (e : FactStatus) :
    notice.expected .established e (some 89) = .negated ∧
    notice.expected .established e (some 90) = e ∧
    notice.expected .established e (some 91) = .established := by
  exact ⟨rfl, rfl, rfl⟩

theorem report_limits (e n a : FactStatus) :
    report.expected .established e (some 59) n a = (.negated, n.and a) ∧
    report.expected .established e (some 60) n a = (e, n.and a) ∧
    report.expected .established e (some 61) n a = (.established, n.and a) := by
  exact ⟨rfl, rfl, rfl⟩

theorem report_only (d : Int) (lo : 60 < d) (hi : d < 90) (e n a : FactStatus) :
    notice.expected .established e (some d) = .negated ∧
    report.expected .established e (some d) n a = (.established, n.and a) := by
  simp [notice, report, compareLead, hi, lo, Int.not_lt.mpr (Int.le_of_lt lo)]

theorem missing_dates (p e n a : FactStatus) :
    notice.expected p e none = .undetermined ∧
    (report.expected p e none n a).1 = .undetermined ∧
    report.expected .established e none n a = (.undetermined, n.and a) := by
  cases p <;> exact ⟨rfl, rfl, rfl⟩

/-- 承接协议未能达成才触发申请安排义务。尚在协商不能直接填作失败。
吊销情形按第4款另查，若与计划并存也不在此选择适用顺位。 -/
@[legal_model] def handover : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_019", "2019-04-23", 23, "3"⟩,
       "电子认证服务提供者未能就业务承接事项与其他电子认证服务提供者达成协议的，应当申请国务院信息产业主管部门安排其他电子认证服务提供者承接其业务。"⟩
     supporting := [⟨report.reading.source, .relatedProvision, "核对承接协商所涉主体和计划。"⟩,
       ⟨⟨⟨.registered "cn_03_019", "2019-04-23", 23, "4"⟩,
         "电子认证服务提供者被依法吊销电子认证许可证书的，其业务承接事项的处理按照国务院信息产业主管部门的规定执行。"⟩,
         .relatedProvision, "吊销另有转致，不能仅凭吊销推定协商失败。"⟩]
     methods := [.literal, .systematic]
     conclusion := "先单列未能达成协议的事实，再查计划内、未吊销情形申请主管部门安排承接的义务。"
     scopeNote := "计划外或涉及吊销转复核。不能由未触发本路径推出无需承接。"
     externalFacts := ["适用主体及计划、依法吊销事实、承接协议结果。"] },
   fun planned revoked agreed =>
     (agreed.not, if planned = .established ∧ revoked = .negated then agreed.not else .undetermined)⟩

theorem handover_iff (p r a : FactStatus) :
    (handover.expected p r a).2 = .established ↔
      p = .established ∧ r = .negated ∧ a = .negated := by
  cases p <;> cases r <;> cases a <;> decide

theorem revocation_pending (p a : FactStatus) :
    handover.expected p .established a = (a.not, .undetermined) ∧
    handover.expected p .undetermined a = (a.not, .undetermined) ∧
    handover.expected p .negated .undetermined = (.undetermined, .undetermined) := by
  cases p <;> cases a <;> decide

-- 单独检查引文位置。只改变条号不会改变计算结果。
example :
    let sources :=
      (requirements.reading.source :: requirements.supporting) ++
      (application.reading.source :: application.supporting) ++
      (decision.reading.source :: decision.supporting) ++
      (followUp.reading.source :: followUp.supporting) ++
      (notice.reading.source :: notice.supporting) ++
      (report.reading.source :: report.supporting) ++
      (handover.reading.source :: handover.supporting)
    sources.map (fun s => (s.provision.article, s.provision.paragraph)) =
      [(17, "1"), (17, "1.1"), (17, "1.2"), (17, "1.3"),
       (17, "1.4"), (17, "1.5"), (17, "1.6"), (18, "1"),
       (17, "1"), (18, "1"), (18, "1"), (23, "1"),
       (23, "2"), (23, "3"), (23, "2"), (23, "4")] := by decide

end CnLaw.Semantics.ElectronicSignature.Certification
