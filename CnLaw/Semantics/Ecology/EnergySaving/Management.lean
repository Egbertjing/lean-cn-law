import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国节约能源法》项目建设与重点用能单位管理
2018-10-26 第二次修正并施行。第15、68条查同一固定资产投资项目，
第27、52、53、55、82条查同一用能单位。未核实或相互冲突的单项证据记为未定。
https://www.mee.gov.cn/ywgz/fgbz/fl/201811/t20181114_673623.shtml
另列国家发展改革委第31号令第3条的程序限制（2025-09-01 起）。
https://zfxxgk.ndrc.gov.cn/web/iteminfo.jsp?id=20529
-/

namespace CnLaw.Semantics.EnergySaving.Management
open CnLaw CnLaw.Organization

/-- 分别查建设单位开工、建成后投产使用、法定审批机关批准建设的禁令。 -/
@[legal_model] structure Bars where
  start : FactStatus
  operate : FactStatus
  approve : FactStatus
  deriving DecidableEq

@[legal_model] def standards : LegalModel (FactStatus → FactStatus → FactStatus → Bars) :=
  ⟨{ source := ⟨⟨.registered "cn_07_011", "2018-10-26", 15, "1"⟩,
       "不符合强制性节能标准的项目，建设单位不得开工建设；已经建成的，不得投入生产、使用。政府投资项目不符合强制性节能标准的，依法负责项目审批的机关不得批准建设。"⟩
     methods := [.literal]
     conclusion := "不达标贯穿三个禁令，建成限定投用，政府投资限定审批。"
     scopeNote := "开工项查开工时应遵守的规则。否定某项不授予许可。"
     externalFacts := ["强制性节能标准不符合、已建成、政府投资。"] },
   fun fails built gov => ⟨fails, fails.and built, fails.and gov⟩⟩

theorem standards_stages (b g : FactStatus) :
    standards.expected .established b g = ⟨.established, b, g⟩ ∧
    standards.expected .negated b g = ⟨.negated, .negated, .negated⟩ := by
  cases b <;> cases g <;> decide

/-- 依办法第2条核定适用范围后，分别返回开工及建成投用的程序禁令。 -/
@[legal_model] def review : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.pending "ndrc-order-31-2025" "固定资产投资项目节能审查和碳排放评价办法",
       "2025-09-01", 3, "1"⟩,
       "未按本办法规定进行节能审查，或节能审查未通过的项目，建设单位不得开工建设，已经建成的不得投入生产、使用。"⟩
     supporting := [⟨⟨⟨.pending "ndrc-order-31-2025" "固定资产投资项目节能审查和碳排放评价办法",
       "2025-09-01", 8, "2"⟩,
       "相关项目应按照相关节能标准、规范建设，节能审查机关对项目不再单独进行节能审查，不再出具节能审查意见。"⟩,
       .companionNorm, "不单独审查不等于违反审查要求。"⟩]
     methods := [.literal, .systematic]
     conclusion := "应审而未按规定审或审查未通过均触发。无需该审查却有未通过记录时保留冲突。"
     scopeNote := "只核本次应否审查与程序禁令，不判整改后恢复。"
     externalFacts := ["是否须审、未按规定审查、审查未通过、建成。"] },
   fun required omitted failed built =>
     if required = .negated ∧ (omitted = .established ∨ failed = .established) then
       (.undetermined, .undetermined)
     else
       let barred := required.and (omitted.or failed)
       (barred, barred.and built)⟩

theorem review_alternatives (b x : FactStatus) :
    review.expected .established .established x b = (.established, b) ∧
    review.expected .established x .established b = (.established, b) ∧
    review.expected .negated .negated .negated b = (.negated, .negated) ∧
    review.expected .negated x .established b = (.undetermined, .undetermined) := by
  cases b <;> cases x <;> decide

/-- 合成对照。技术标准达标仍可能违反审查程序。 -/
theorem distinct_grounds (g : FactStatus) :
    (standards.expected .negated .established g).operate = .negated ∧
    (review.expected .established .established .negated .established).2 = .established := by
  cases g <;> decide

/-- 首项为停建或停产停用并限期改造的触发条件，次项为报请关闭条件。 -/
@[legal_model] def enforcement : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_011", "2018-10-26", 68, "2"⟩,
       "固定资产投资项目建设单位开工建设不符合强制性节能标准的项目或者将该项目投入生产、使用的，由管理节能工作的部门责令停止建设或者停止生产、使用，限期改造；不能改造或者逾期不改造的生产性项目，由管理节能工作的部门报请本级人民政府按照国务院规定的权限责令关闭。"⟩
     supporting := [⟨standards.reading.source, .relatedProvision, "沿用强制性标准事实。"⟩]
     methods := [.literal, .systematic]
     conclusion := "开工或投用任一即可。报请另须生产性且不能改造或逾期不改造。"
     scopeNote := "仅核节能主管部门的启动条件，不认定政府已决定关闭。"
     externalFacts := ["行为时不达标、建设单位已开工、已投产或使用、生产性、不能改造、经限改逾期未改造。"] },
   fun fails started used productive impossible overdue =>
     let trigger := fails.and (started.or used)
     (trigger, trigger.and (productive.and (impossible.or overdue)))⟩

theorem referral_iff (f s u p i d : FactStatus) :
    (enforcement.expected f s u p i d).2 = .established ↔
      f = .established ∧ (s = .established ∨ u = .established) ∧
      p = .established ∧ (i = .established ∨ d = .established) := by
  have alt (x y : FactStatus) : x.or y = .established ↔
      x = .established ∨ y = .established := by cases x <;> cases y <;> decide
  change (f.and (s.or u)).and (p.and (i.or d)) = _ ↔ _
  simp only [FactStatus.and_eq_established_iff, alt, and_assoc]

theorem nonproductive (u i d : FactStatus) :
    enforcement.expected .established .established u .negated i d =
      (.established, .negated) := by
  cases u <;> cases i <;> cases d <;> decide

/-- 第27条第2款。两项制度、按能源类别计量和统计、数据质量分别取证。 -/
@[legal_model] structure Records where
  consumptionSystem : FactStatus
  analysisSystem : FactStatus
  meteredByKind : FactStatus
  countedByKind : FactStatus
  truthful : FactStatus
  complete : FactStatus

@[legal_model] def recordsDuty : LegalModel (Records → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_011", "2018-10-26", 27, "2"⟩,
       "用能单位应当建立能源消费统计和能源利用状况分析制度，对各类能源的消费实行分类计量和统计，并确保能源消费统计数据真实、完整。"⟩
     methods := [.literal]
     conclusion := "制度、分类记录和数据质量均须满足，真实不能替代完整。"
     scopeNote := "适用于用能单位，不以重点身份为前提，不判断器具检定。" },
   fun r => .all [r.consumptionSystem, r.analysisSystem, r.meteredByKind,
     r.countedByKind, r.truthful, r.complete]⟩

theorem records_iff (r : Records) :
    recordsDuty.expected r = .established ↔
    r.consumptionSystem = .established ∧ r.analysisSystem = .established ∧
    r.meteredByKind = .established ∧ r.countedByKind = .established ∧
    r.truthful = .established ∧ r.complete = .established := by
  simp [recordsDuty, FactStatus.all_eq_established_iff]

/-- 年综合能源消费总量为分子除以正分母，单位为吨标准煤。缺证传 none。 -/
@[legal_model] structure UnitFacts where
  annual : Option (Nat × {d : Nat // 0 < d})
  /-- 国务院有关部门指定。 -/
  central : FactStatus
  /-- 省、自治区、直辖市人民政府管理节能工作的部门指定。 -/
  provincial : FactStatus

@[legal_model] def automatic : LegalModel (Nat → {d : Nat // 0 < d} → Bool) :=
  ⟨{ source := ⟨⟨.registered "cn_07_011", "2018-10-26", 52, "2.1"⟩,
       "（一）年综合能源消费总量一万吨标准煤以上的用能单位；"⟩
     methods := [.literal]
     conclusion := "以上含本数，一万吨起无需指定。"
     scopeNote := "仅核第1项。分子同门槛乘正分母比较。" },
   fun n d => decide (10000 * d.val ≤ n)⟩

@[legal_model] def keyUnit : LegalModel (UnitFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_011", "2018-10-26", 52, "2.2"⟩,
       "（二）国务院有关部门或者省、自治区、直辖市人民政府管理节能工作的部门指定的年综合能源消费总量五千吨以上不满一万吨标准煤的用能单位。"⟩
     supporting := [⟨automatic.reading.source, .relatedProvision, "第1项先覆盖一万吨以上。"⟩]
     methods := [.literal, .systematic]
     conclusion := "以上含五千，不满排除一万。中间区间任一路有权指定即可。"
     scopeNote := "仅对用能单位核身份。指定事实独立于能耗，不能突破最低线。"
     externalFacts := ["同一年度总量及两类部门的有效指定证据。"] },
   fun u => match u.annual with
     | none => .undetermined
     | some (n,d) =>
       if automatic.expected n d then .established
       else if n < 5000 * d.val then .negated
       else u.central.or u.provincial⟩

theorem key_bands (n : Nat) (d : {d : Nat // 0 < d}) (c p : FactStatus) :
    let k := keyUnit.expected ⟨some (n,d), c, p⟩
    (n < 5000 * d.val → k = .negated) ∧
    (5000 * d.val ≤ n → n < 10000 * d.val → k = c.or p) ∧
    (10000 * d.val ≤ n → k = .established) := by
  simp [keyUnit, automatic]
  split <;> try split
  all_goals grind

theorem key_edges (c p : FactStatus) :
    let k := fun n => keyUnit.expected ⟨some (n, ⟨1, by decide⟩), c, p⟩
    k 4999 = .negated ∧ k 5000 = c.or p ∧ k 5001 = c.or p ∧
    k 9999 = c.or p ∧ k 10000 = .established ∧ k 10001 = .established := by
  cases c <;> cases p <;> decide

theorem designated (n : Nat) (h : 5000 ≤ n) (l : n < 10000) (c p : FactStatus) :
    keyUnit.expected ⟨some (n, ⟨1, by decide⟩), c, p⟩ = .established ↔
    c = .established ∨ p = .established := by
  rw [(key_bands n ⟨1, by decide⟩ c p).2.1 (by simpa) (by simpa)]
  cases c <;> cases p <;> decide

/-- 同一报送年度，分别核实是否在该年度向节能主管部门报送、所报是否覆盖上年度。
未报送时第二项无从核实，不妨碍判定未履行。 -/
@[legal_model] def annualReport : LegalModel (UnitFacts → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_011", "2018-10-26", 53, "1"⟩,
       "重点用能单位应当每年向管理节能工作的部门报送上年度的能源利用状况报告。"⟩
     supporting := [⟨keyUnit.reading.source, .relatedProvision, "依第52条两项核定重点身份。"⟩]
     methods := [.literal, .systematic]
     conclusion := "按年查报送对象和报告所属年度，两项同时满足才符合本句。"
     scopeNote := "仅在重点身份成立时评价履行。年度尚未结束且仍可报送时，尚未报送传未定。"
     externalFacts := ["年度内向法定部门报送、报告针对上一年度。"] },
   fun u filed prior => if keyUnit.expected u = .established then filed.and prior else .undetermined⟩

theorem annual_iff (u : UnitFacts) (f y : FactStatus) :
    annualReport.expected u f y = .established ↔
    keyUnit.expected u = .established ∧ f = .established ∧ y = .established := by
  by_cases h : keyUnit.expected u = .established <;> simp [annualReport, h, FactStatus.and_eq_established_iff]

/-- 对同一负责人逐项查资格与聘任，备案按两类收件部门分别核实。 -/
@[legal_model] structure Staffing where
  post : FactStatus
  expertise : FactStatus
  experience : FactStatus
  intermediateOrHigher : FactStatus
  appointed : FactStatus
  filedEnergy : FactStatus
  filedRelated : FactStatus

@[legal_model] def staffingDuty : LegalModel (UnitFacts → Staffing → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_011", "2018-10-26", 55, "1"⟩,
       "重点用能单位应当设立能源管理岗位，在具有节能专业知识、实际经验以及中级以上技术职称的人员中聘任能源管理负责人，并报管理节能工作的部门和有关部门备案。"⟩
     supporting := [⟨keyUnit.reading.source, .relatedProvision, "沿用第52条身份判断。"⟩]
     methods := [.literal, .systematic]
     conclusion := "中级即满足职称条件。三项资格、设岗、聘任和两方备案均须核实。"
     scopeNote := "仅评价重点单位第一款履行，不推定备案生效或处罚。"
     externalFacts := ["实际岗位、受聘人的专业知识、经验和职称、聘任及两方收件情况。"] },
   fun u a => if keyUnit.expected u = .established then
       .all [a.post, a.expertise, a.experience, a.intermediateOrHigher,
         a.appointed, a.filedEnergy, a.filedRelated]
     else .undetermined⟩

theorem staffing_iff (u : UnitFacts) (a : Staffing) :
    staffingDuty.expected u a = .established ↔
    keyUnit.expected u = .established ∧ a.post = .established ∧
    a.expertise = .established ∧ a.experience = .established ∧
    a.intermediateOrHigher = .established ∧ a.appointed = .established ∧
    a.filedEnergy = .established ∧ a.filedRelated = .established := by
  by_cases h : keyUnit.expected u = .established <;> simp [staffingDuty, h, FactStatus.all_eq_established_iff]

theorem second_filing (u : UnitFacts) (h : keyUnit.expected u = .established) (other : FactStatus) :
    staffingDuty.expected u
      ⟨.established, .established, .established, .established, .established, .established, other⟩ =
      other := by
  cases other <;> simp [staffingDuty, h, FactStatus.all, FactStatus.established_and,
    FactStatus.and_established]

theorem outside_scope (u : UnitFacts) (h : keyUnit.expected u ≠ .established)
    (f y : FactStatus) (a : Staffing) :
    annualReport.expected u f y = .undetermined ∧
    staffingDuty.expected u a = .undetermined := by
  simp [annualReport, staffingDuty, h]

/-- 第82条。首项查应责令限改，次项查罚款的程序与行为条件。
其他报送瑕疵和不实内容分别核定，避免把第一句的履行等同于整份报告合格。 -/
@[legal_model] def reportResponse : LegalModel
    (UnitFacts → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_011", "2018-10-26", 82, "1"⟩,
       "重点用能单位未按照本法规定报送能源利用状况报告或者报告内容不实的，由管理节能工作的部门责令限期改正；逾期不改正的，处一万元以上五万元以下罚款。"⟩
     supporting := [⟨annualReport.reading.source, .relatedProvision, "核对年度、收件部门及上年度报告。"⟩]
     methods := [.literal, .systematic]
     conclusion := "未按规定报送或内容不实应限改。实际责令后逾期未改才满足本条罚款条件。"
     scopeNote := "身份未确证不评价。无责令却记逾期时仅后项未决。不计算金额或个案处罚。"
     externalFacts := ["年度报送、上年度、其他违反本法报送要求、内容不实、实际限改、该令逾期未改。"] },
   fun u filed prior other falseContent ordered overdue =>
     if keyUnit.expected u = .established then
       let breach := ((annualReport.expected u filed prior).not.or other).or falseContent
       (breach, if ordered = .negated ∧ overdue = .established then .undetermined
                else breach.and (ordered.and overdue))
     else (.undetermined, .undetermined)⟩

theorem response_steps (u : UnitFacts) (h : keyUnit.expected u = .established)
    (f y x z : FactStatus) :
    let breach := ((f.and y).not.or x).or z
    reportResponse.expected u f y x z .established .established = (breach, breach) ∧
    reportResponse.expected u f y x z .negated .negated = (breach, .negated) ∧
    reportResponse.expected u f y x z .negated .established = (breach, .undetermined) := by
  simp only [reportResponse, annualReport, h, ↓reduceIte, FactStatus.and_established]
  generalize ((f.and y).not.or x).or z = b
  cases b <;> decide

theorem inaccurate_report (u : UnitFacts) (h : keyUnit.expected u = .established)
    (x d : FactStatus) :
    reportResponse.expected u .established .established x .established .established d =
      (.established, d) := by
  cases x <;> cases d <;> simp only [reportResponse, annualReport, h, ↓reduceIte] <;> decide

theorem unknown_consumption (c p f y x z o d : FactStatus) (a : Staffing) :
    let u : UnitFacts := ⟨none, c, p⟩
    keyUnit.expected u = .undetermined ∧ annualReport.expected u f y = .undetermined ∧
    staffingDuty.expected u a = .undetermined ∧
    reportResponse.expected u f y x z o d = (.undetermined, .undetermined) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

example : keyUnit.expected ⟨some (19999, ⟨2, by decide⟩), .negated, .negated⟩ = .negated := by decide

/-- 同一报告的罚款条件不因单有责令或逾期记录而成立。 -/
theorem fine_conditions (u : UnitFacts) (f y x z o d : FactStatus) :
    (reportResponse.expected u f y x z o d).2 = .established ↔
    keyUnit.expected u = .established ∧
    (((f.and y).not.or x).or z) = .established ∧ o = .established ∧ d = .established := by
  by_cases h : keyUnit.expected u = .established
  · cases o <;> cases d <;>
      simp [reportResponse, annualReport, h, FactStatus.and_eq_established_iff]
  · simp [reportResponse, h]

-- 同一条有不同款项，同一问题又跨越法律与规章，回归时逐一核定位。
example :
    ([standards.reading.source, enforcement.reading.source, recordsDuty.reading.source,
      automatic.reading.source, keyUnit.reading.source, annualReport.reading.source,
      staffingDuty.reading.source, reportResponse.reading.source].map
      (fun t => (t.provision.article, t.provision.paragraph))) =
      [(15,"1"), (68,"2"), (27,"2"), (52,"2.1"), (52,"2.2"), (53,"1"), (55,"1"), (82,"1")] ∧
    review.reading.source.provision.article = 3 ∧
    review.reading.supporting.map (fun s => s.source.provision.article) = [8] := by exact ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.EnergySaving.Management
