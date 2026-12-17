import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国网络安全法》第三章（2025年修正，2026-01-01施行）
https://www.cac.gov.cn/2025-12/29/c_1768735112911946.htm

第23、24、26、27条分别核对日志、产品风险、实名与事件处置。
第36、39、40条核对关键信息基础设施运营者的演练、存储和年度评估。
每次针对同一主体、同一事项。主体参数包含本法适用性，特别主体参数已含网络运营者资格。
事实冲突交外部核查，未核实的主体不能产生肯定或否定结论。各项只输出所问条件或履行事实。
-/

namespace CnLaw.Semantics.Cybersecurity.Operations
open CnLaw CnLaw.Organization

/-- 仅向适格主体传递判断，其他情形不能由该条得出结论。 -/
@[legal_model] def forSubject (subject result : FactStatus) : FactStatus :=
  if subject = .established then result else .undetermined

/-- 月数为相关日志实际连续留存的完整月数。起算和月界尚未核定时传入 none。 -/
@[legal_model] def retention : LegalModel (FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_048", "2026-01-01"⟩ 23 "1.3"
        "（三）采取监测、记录网络运行状态、网络安全事件的技术措施，并按照规定留存相关的网络日志不少于六个月；"
     supporting := [⟨.inEdition ⟨"cn_05_048", "2026-01-01"⟩ 23 "1"
        "国家实行网络安全等级保护制度。网络运营者应当按照网络安全等级保护制度的要求，履行下列安全保护义务，保障网络免受干扰、破坏或者未经授权的访问，防止网络数据泄露或者被窃取、篡改：", .relatedProvision, "本项适用于网络运营者。"⟩]
     methods := [.literal]
     conclusion := "不少于包含六个月本数。"
     scopeNote := "只判时长，不换算固定日数。"
     externalFacts := ["网络运营者资格、已核定的完整月数。"] },
   fun operator months => forSubject operator (match months with
     | none => .undetermined
     | some n => .ofBool (decide (6 ≤ n)))⟩

theorem retention_iff (op : FactStatus) (n : Nat) :
    retention.expected op (some n) = .established ↔ op = .established ∧ 5 < n := by
  cases op <;> by_cases h : 6 ≤ n <;> simp [retention, forSubject, h, FactStatus.ofBool] <;> omega

theorem retention_edges (op : FactStatus) :
    retention.expected op none = .undetermined ∧
    (∀ n, op ≠ .established → retention.expected op (some n) = .undetermined) ∧
    (op = .established →
      retention.expected op (some 0) = .negated ∧ retention.expected op (some 5) = .negated ∧
      retention.expected op (some 6) = .established ∧ retention.expected op (some 7) = .established) := by
  cases op <;> simp [retention, forSubject, FactStatus.ofBool]

/-- 第23条第（三）项的两类对象。 -/
@[legal_model, legal_non_action] inductive LogTarget where
  | operation | incident
  deriving DecidableEq, Repr

@[legal_model] def targets : LegalModel (List LogTarget) :=
  ⟨{ retention.reading with
     source := retention.reading.source.atPosition 23 "1.3" "采取监测、记录网络运行状态、网络安全事件的技术措施"
     conclusion := "运行状态和安全事件均在监测和记录范围内。"
     scopeNote := "这里只列措施所及对象。"
     externalFacts := [] }, [.operation, .incident]⟩

@[legal_model] def targetTerms : LegalModel.EnumerationMapping targets :=
  { entries := [("网络运行状态", [.operation]), ("网络安全事件", [.incident])] }

/-- 监测和记录措施各须覆盖运行状态及安全事件。留存是否符合其他规定另核。 -/
@[legal_model] structure LogEvidence where
  monitored : LogTarget → FactStatus
  recorded : LogTarget → FactStatus
  otherwisePrescribed : FactStatus
  months : Option Nat

@[legal_model] def logging : LegalModel (FactStatus → LogEvidence → FactStatus) :=
  ⟨{ retention.reading with
     conclusion := "技术措施与按规定留存须同时具备，延长留存不能替代监测或记录。"
     scopeNote := "只核第（三）项。"
     externalFacts := ["网络运营者资格、监测与记录覆盖、其他留存要求、留存月数。"] },
   fun op e => forSubject op ((FactStatus.all (targets.expected.map e.monitored)).and
     ((FactStatus.all (targets.expected.map e.recorded)).and
     (e.otherwisePrescribed.and (retention.expected op e.months))))⟩

theorem logging_iff (e : LogEvidence) :
    logging.expected .established e = .established ↔
    e.monitored .operation = .established ∧ e.monitored .incident = .established ∧
    e.recorded .operation = .established ∧ e.recorded .incident = .established ∧
    e.otherwisePrescribed = .established ∧ retention.expected .established e.months = .established := by
  simp [logging, targets, FactStatus.all, forSubject, FactStatus.and_eq_established_iff, and_assoc]

/-- 提供者是否设置恶意程序与发现风险后是否尚缺必要处置分别判断。 -/
@[legal_model] structure ProductFacts where
  planted : FactStatus
  discoveredRisk : FactStatus
  immediateRemedy : FactStatus
  timelyNotice : FactStatus
  reported : FactStatus

@[legal_model] def product : LegalModel (FactStatus → ProductFacts → FactStatus × FactStatus) :=
  ⟨{ source := retention.reading.source.atPosition 24 "1"
        "网络产品、服务的提供者不得设置恶意程序；发现其网络产品、服务存在安全缺陷、漏洞等风险时，应当立即采取补救措施，按照规定及时告知用户并向有关主管部门报告。"
     methods := [.literal]
     conclusion := "设置禁令不以发现风险为条件。发现本产品或服务风险后补救、告知和报告缺一即有缺项。"
     scopeNote := "限第一款第二句，不判断强制标准符合性。风险包括安全缺陷、漏洞及其他已核定风险。"
     externalFacts := ["提供者资格、设置与发现事实、立即补救、按规定及时告知用户及向有关主管部门报告。"] },
   fun provider f =>
     (forSubject provider f.planted, forSubject provider (f.discoveredRisk.and
       (f.immediateRemedy.and (f.timelyNotice.and f.reported)).not))⟩

theorem response_missing_iff (f : ProductFacts) :
    (product.expected .established f).2 = .established ↔
    f.discoveredRisk = .established ∧
      (f.immediateRemedy = .negated ∨ f.timelyNotice = .negated ∨ f.reported = .negated) := by
  simp [product, forSubject, FactStatus.and_eq_established_iff]
  cases f.immediateRemedy <;> cases f.timelyNotice <;> cases f.reported <;> simp [FactStatus.and, FactStatus.not]

theorem ban_independent (f : ProductFacts) :
    product.expected .established { f with planted := .established, discoveredRisk := .negated } =
      (.established, .negated) := by rfl

example : product.expected .established
    ⟨.negated, .established, .established, .undetermined, .established⟩ =
      (.negated, .undetermined) := by decide

/-- 第26条明列的服务种类。固定电话、移动电话均指入网手续。 -/
@[legal_model, legal_non_action] inductive Service where
  | access | domain | fixed | mobile | publication | messaging
  deriving DecidableEq, Repr

@[legal_model] def services : LegalModel (List Service) :=
  ⟨{ source := retention.reading.source.atPosition 26 "1"
        "网络运营者为用户办理网络接入、域名注册服务，办理固定电话、移动电话等入网手续，或者为用户提供信息发布、即时通讯等服务"
     methods := [.literal]
     conclusion := "列出明示服务，两处等字所及的其他事项另核。"
     scopeNote := "不把所有网络服务一律纳入。" },
   [.access, .domain, .fixed, .mobile, .publication, .messaging]⟩

@[legal_model] def serviceTerms : LegalModel.EnumerationMapping services :=
  { entries := [("网络接入", [.access]), ("域名注册", [.domain]), ("固定电话", [.fixed]),
                ("移动电话", [.mobile]), ("信息发布", [.publication]), ("即时通讯", [.messaging])] }

/-- 明列服务用对应类别，其他服务或类别未明时用外部核定的涵盖状态。 -/
@[legal_model] structure IdentityFacts where
  service : Sum Service FactStatus
  signing : FactStatus
  confirming : FactStatus
  supplied : FactStatus

/-- 依次输出此时须索取身份信息、不得提供相关服务。 -/
@[legal_model] def identity : LegalModel (FactStatus → IdentityFacts → FactStatus × FactStatus) :=
  ⟨{ source := retention.reading.source.atPosition 26 "1" "网络运营者为用户办理网络接入、域名注册服务，办理固定电话、移动电话等入网手续，或者为用户提供信息发布、即时通讯等服务，在与用户签订协议或者确认提供服务时，应当要求用户提供真实身份信息。用户不提供真实身份信息的，网络运营者不得为其提供相关服务。"
     methods := [.literal]
     conclusion := "签约或确认提供服务触发索取义务。不提供真实身份信息即禁止提供相关服务，无须明示拒绝。"
     scopeNote := "只判这两项要求，不授予服务许可。"
     externalFacts := ["运营者资格、服务归类、签约与确认时点、用户是否提供真实身份信息。"] },
   fun op f =>
     let covered := match f.service with
       | .inl s => FactStatus.ofBool (services.expected.contains s)
       | .inr status => status
     (forSubject op (covered.and (f.signing.or f.confirming)), forSubject op (covered.and f.supplied.not))⟩

theorem listed_duties (s : Service) (a b u : FactStatus) :
    identity.expected .established ⟨.inl s, a, b, u⟩ = (a.or b, u.not) := by
  cases s <;> change (FactStatus.established.and _, FactStatus.established.and _) = _ <;>
    rw [FactStatus.established_and, FactStatus.established_and]

theorem no_service (s : Service) (a b : FactStatus) :
    (identity.expected .established ⟨.inl s, a, b, .negated⟩).2 = .established ∧
    (identity.expected .established ⟨.inl s, a, b, .undetermined⟩).2 = .undetermined := by
  rw [listed_duties, listed_duties]
  exact ⟨rfl, rfl⟩

theorem open_scope (status : FactStatus) :
    identity.expected .established ⟨.inr status, .negated, .established, .negated⟩ =
      (status, status) := by cases status <;> decide

/-- 第27条的预案制定事实与事件发生后的处置缺项分列。 -/
@[legal_model] structure Incident where
  plan : FactStatus
  occurred : FactStatus
  activatedImmediately : FactStatus
  remedied : FactStatus
  reported : FactStatus

@[legal_model] def response : LegalModel (FactStatus → Incident → FactStatus × FactStatus) :=
  ⟨{ source := retention.reading.source.atPosition 27 "1" "网络运营者应当制定网络安全事件应急预案，及时处置系统漏洞、计算机病毒、网络攻击、网络侵入等安全风险；在发生危害网络安全的事件时，立即启动应急预案，采取相应的补救措施，并按照规定向有关主管部门报告。"
     methods := [.literal]
     conclusion := "制定预案不以事件发生为条件。事件发生后须立即启动预案、采取补救措施并按规定报告。"
     scopeNote := "不评价事前风险处置。未制定却称已启动同一预案时，处置结果待核。"
     externalFacts := ["运营者身份、预案制定、危害网络安全事件、立即启动、相应补救、按规定向有关主管部门报告。"] },
   fun op f =>
     (forSubject op f.plan, forSubject op
       (if f.plan = .negated ∧ f.activatedImmediately = .established then .undetermined
        else f.occurred.and (f.activatedImmediately.and (f.remedied.and f.reported)).not))⟩

theorem incident_gap (f : Incident) :
    (response.expected .established { f with plan := .established, occurred := .established }).2 =
      .established ↔
    f.activatedImmediately = .negated ∨ f.remedied = .negated ∨ f.reported = .negated := by
  cases ha : f.activatedImmediately <;> cases hb : f.remedied <;> cases hc : f.reported <;>
    simp_all [response, forSubject, FactStatus.and, FactStatus.not]

theorem inconsistent_activation (f : Incident) :
    (response.expected .established
      { f with plan := .negated, activatedImmediately := .established }).2 = .undetermined := by rfl

/-- 同一网络的两项履行判断。普通运营者仍可核对日志，特别项只对关基运营者判断。 -/
@[legal_model] def layers :
    LegalModel (FactStatus → FactStatus → LogEvidence → Incident → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := retention.reading.source.atPosition 36 "1.4" "（四）制定网络安全事件应急预案，并定期进行演练；"
     methods := [.literal, .systematic]
     supporting := [⟨retention.reading.source.atPosition 36 "1" "除本法第二十三条的规定外，关键信息基础设施的运营者还应当履行下列安全保护义务：",
                      .relatedProvision, "特别义务叠加适用。"⟩,
                    ⟨logging.reading.source, .relatedProvision, "一般义务中的日志要求。"⟩,
                    ⟨response.reading.source, .relatedProvision, "同一网络安全事件应急预案。"⟩]
     conclusion := "分别核对日志和预案演练，任一项达标都不能抵销另一项的缺失。"
     scopeNote := "第二项仅核关键信息基础设施。未制定却称已演练该预案时第二项待核。"
     externalFacts := ["网络运营者资格、关键信息基础设施运营者资格、日志证据、预案和定期演练事实。"] },
   fun op critical logs f drill =>
     let plan := (response.expected op f).1
     (logging.expected op logs, forSubject (op.and critical)
       (if plan = .negated ∧ drill = .established then .undetermined else plan.and drill))⟩

theorem cumulative (e : LogEvidence) (f : Incident) (d : FactStatus) :
    layers.expected .established .established e f d = (.established, .established) ↔
    logging.expected .established e = .established ∧ f.plan = .established ∧ d = .established := by
  simp [layers, response, forSubject, FactStatus.and, Prod.mk.injEq]
  cases f.plan <;> cases d <;> simp

theorem general_survives (e : LogEvidence) (f : Incident) (d c : FactStatus) (h : c ≠ .established) :
    layers.expected .established c e f d = (logging.expected .established e, .undetermined) := by
  cases c <;> simp_all [layers, forSubject, FactStatus.and]

example (f : Incident) :
    layers.expected .established .established ⟨fun _ => .established, fun _ => .established, .established, some 5⟩
      { f with plan := .established } .established = (.negated, .established) := by rfl

/-- 第39条的存储对象，按类别分别查证。 -/
@[legal_model, legal_non_action] inductive DataKind where
  | personal | important
  deriving DecidableEq, Repr

@[legal_model] def kinds : LegalModel (List DataKind) :=
  ⟨{ source := retention.reading.source.atPosition 39 "1"
        "关键信息基础设施的运营者在中华人民共和国境内运营中收集和产生的个人信息和重要数据应当在境内存储。"
     methods := [.literal]
     conclusion := "个人信息和重要数据分别列入保护范围。"
     scopeNote := "具体分类依有关规范核定。" }, [.personal, .important]⟩

@[legal_model] def kindTerms : LegalModel.EnumerationMapping kinds :=
  { entries := [("个人信息", [.personal]), ("重要数据", [.important])] }

/-- 同一批数据。来源按境内运营中收集和产生的法定范围核定，类别可以重合。 -/
@[legal_model] structure DataFacts where
  domesticOrigin : FactStatus
  belongs : DataKind → FactStatus
  necessaryBusinessTransfer : FactStatus
  overridingRule : FactStatus

/-- 第一项为境内存储要求，第二项为本条通常评估路径。另有规定时不代判其效果。 -/
@[legal_model] def storage : LegalModel (FactStatus → DataFacts → FactStatus × FactStatus) :=
  ⟨{ source := retention.reading.source.atPosition 39 "1" "关键信息基础设施的运营者在中华人民共和国境内运营中收集和产生的个人信息和重要数据应当在境内存储。因业务需要，确需向境外提供的，应当按照国家网信部门会同国务院有关部门制定的办法进行安全评估；法律、行政法规另有规定的，依照其规定。"
     methods := [.literal]
     conclusion := "两类数据任一即足。境内存储要求单列，业务确需出境再查通常评估路径。"
     scopeNote := "第二句但书按出境评估处理。另有规定或其适用未明时，不能由本条确定评估结论。"
     externalFacts := ["关基运营者资格、境内运营来源、个人信息和重要数据认定、因业务需要确需出境、适用的法律或行政法规另有规定。"] },
   fun critical f =>
     let covered := (kinds.expected.map f.belongs).foldr FactStatus.or .negated
     let localDuty := forSubject critical (f.domesticOrigin.and covered)
     (localDuty, forSubject critical
       (forSubject f.overridingRule.not (localDuty.and f.necessaryBusinessTransfer)))⟩

theorem storage_iff (f : DataFacts) :
    (storage.expected .established f).1 = .established ↔
    f.domesticOrigin = .established ∧ (f.belongs .personal = .established ∨ f.belongs .important = .established) := by
  simp [storage, kinds, forSubject, FactStatus.and_eq_established_iff]
  cases f.belongs .personal <;> cases f.belongs .important <;> simp [FactStatus.or]

theorem assessment_iff (f : DataFacts) :
    (storage.expected .established f).2 = .established ↔
    f.overridingRule = .negated ∧ (storage.expected .established f).1 = .established ∧
    f.necessaryBusinessTransfer = .established := by
  cases h : f.overridingRule <;> simp [storage, forSubject, h, FactStatus.not, FactStatus.and_eq_established_iff]

theorem special_pending (f : DataFacts) (h : f.overridingRule ≠ .negated) :
    (storage.expected .established f).2 = .undetermined := by
  cases e : f.overridingRule <;> simp_all [storage, forSubject, FactStatus.not]

/-- 同一年度，分别统计自行和委托网络安全服务机构完成的合格检测评估。
只计同时覆盖本网络安全性和可能风险的次数。两项报送针对这些评估。 -/
@[legal_model] structure AnnualFacts where
  own : Option Nat
  commissioned : Option Nat
  findingsFiled : FactStatus
  improvementsFiled : FactStatus

@[legal_model] def annual : LegalModel (FactStatus → AnnualFacts → FactStatus × FactStatus) :=
  ⟨{ source := retention.reading.source.atPosition 40 "1" "关键信息基础设施的运营者应当自行或者委托网络安全服务机构对其网络的安全性和可能存在的风险每年至少进行一次检测评估，并将检测评估情况和改进措施报送相关负责关键信息基础设施安全保护工作的部门。"
     methods := [.literal]
     conclusion := "任一路径达到一次即满足年度次数。连同报送要求一并满足还须报送情况及改进措施。"
     scopeNote := "第一项只核次数，第二项合核次数和两类报送。零次却称已报送本年度该评估材料时合核待定。"
     externalFacts := ["关基运营者资格、统计年度、两路完成次数、两类材料向法定保护工作部门报送的事实。"] },
   fun critical f =>
     let counted := fun n : Option Nat => match n with
       | none => FactStatus.undetermined
       | some k => FactStatus.ofBool (decide (1 ≤ k))
     let enough := (counted f.own).or (counted f.commissioned)
     (forSubject critical enough, forSubject critical
       (if enough = .negated ∧ f.findingsFiled.or f.improvementsFiled = .established then .undetermined
        else enough.and (f.findingsFiled.and f.improvementsFiled)))⟩

theorem annual_count (f : AnnualFacts) (a b : Nat) :
    (annual.expected .established { f with own := some a, commissioned := some b }).1 =
      .established ↔ 0 < a + b := by
  cases a <;> cases b <;> simp [annual, forSubject, FactStatus.ofBool, FactStatus.or] <;> omega

theorem annual_unknown (f : AnnualFacts) (n : Option Nat) :
    (annual.expected .established { f with own := n, commissioned := none }).1 =
      (annual.expected .established { f with own := none, commissioned := n }).1 ∧
    (annual.expected .established { f with own := n, commissioned := none }).1 =
      (if n.getD 0 = 0 then .undetermined else .established) := by
  cases n with
  | none => exact ⟨rfl, rfl⟩
  | some k => cases k <;> simp [annual, forSubject, FactStatus.ofBool, FactStatus.or]

theorem annual_filing (f : AnnualFacts) :
    (annual.expected .established f).2 = .established ↔
    (annual.expected .established f).1 = .established ∧
    f.findingsFiled = .established ∧ f.improvementsFiled = .established := by
  simp [annual, forSubject]
  grind [FactStatus.and_eq_established_iff]

/-- 年度次数的相邻点，以及零次与报送事实矛盾的情形。 -/
theorem annual_edges (f : AnnualFacts) :
    (annual.expected .established { f with own := some 0, commissioned := some 0 }).1 = .negated ∧
    (annual.expected .established { f with own := some 1, commissioned := some 0 }).1 = .established ∧
    (annual.expected .established { f with own := some 0, commissioned := some 2 }).1 = .established ∧
    (annual.expected .established { f with own := some 0, commissioned := some 0, findingsFiled := .established }).2 = .undetermined := by
  cases f with
  | mk a b c d => cases d <;> exact ⟨rfl, rfl, rfl, rfl⟩

-- 防止条号变动后，计算仍正确却指向错误的法源。含两处统领句及明列范围。
example :
    ([retention.reading, targets.reading, logging.reading, product.reading, services.reading,
      identity.reading, response.reading, layers.reading, kinds.reading, storage.reading, annual.reading].map
      (fun r => (r.source.provision.article, r.source.provision.paragraph))) =
      [(23, "1.3"), (23, "1.3"), (23, "1.3"), (24, "1"), (26, "1"), (26, "1"),
       (27, "1"), (36, "1.4"), (39, "1"), (39, "1"), (40, "1")] ∧
    retention.reading.supporting.map (fun s => s.source.provision.article) = [23] ∧
    layers.reading.supporting.map (fun s => s.source.provision.article) = [36, 23, 27] := by decide

end CnLaw.Semantics.Cybersecurity.Operations

