import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国预算法》预算草案、执行与调整
2018-12-29 第二次修正并施行。第44、52条按不同事件分段计日，
第40、35、66条按分核对比例、余额、收入，第67、71、69条区分调整事由与批准。
https://jdjc.mof.gov.cn/fgzd/202111/t20211111_3765227.htm
配套《中华人民共和国预算法实施条例》自2020-10-01施行。
https://app.www.gov.cn/govdata/gov/202008/20/461993/article.html

各问独立核实主体和事实。日数为已依法核算的间隔，同日须另核先后。
主体、期间方向或事实记录冲突时不输入确定日数。金额均为同一口径下已核定的非负整数分。
-/

namespace CnLaw.Semantics.Budget.Process
open CnLaw CnLaw.Organization

@[legal_auxiliary "将可缺失的自然数按指定布尔判据提升为三值结果"]
def checkNumber (p : Nat → Bool) : Option Nat → FactStatus
  | none => .undetermined
  | some d => .ofBool (p d)

/-! 第44条。输入分别指各款指定机关之间的提交或送交距会议的日数。 -/

@[legal_model] def centralDraft : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_019", "2018-12-29", 44, "1"⟩,
        "国务院财政部门应当在每年全国人民代表大会会议举行的四十五日前，将中央预算草案的初步方案提交全国人民代表大会财政经济委员会进行初步审查。"⟩
     methods := [.literal]
     conclusion := "中央财政部门向全国人大财经委提交至少提前45日。"
     scopeNote := "仅核本款初步方案的提前量，未核准间隔留待查证。"
     externalFacts := ["本款提交距会议举行的法定日数。"] },
   checkNumber fun d => decide (45 ≤ d)⟩

@[legal_model] def provinceDraft : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_019", "2018-12-29", 44, "2"⟩,
        "省、自治区、直辖市政府财政部门应当在本级人民代表大会会议举行的三十日前，将本级预算草案的初步方案提交本级人民代表大会有关专门委员会进行初步审查。"⟩
     methods := [.literal]
     conclusion := "省级财政部门向本级人大有关专门委员会提交至少提前30日。"
     scopeNote := "仅核本款初步方案的提前量，未核准间隔留待查证。"
     externalFacts := ["本款提交距会议举行的法定日数。"] },
   checkNumber fun d => decide (30 ≤ d)⟩

@[legal_model] def cityDraft : LegalModel (Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_019", "2018-12-29", 44, "3"⟩,
        "设区的市、自治州政府财政部门应当在本级人民代表大会会议举行的三十日前，将本级预算草案的初步方案提交本级人民代表大会有关专门委员会进行初步审查，或者送交本级人民代表大会常务委员会有关工作机构征求意见。"⟩
     methods := [.literal]
     conclusion := "初审与征求意见任一路径达到30日提前量即可。"
     scopeNote := "仅核本款初步方案的提前量，未核准间隔留待查证。"
     externalFacts := ["依次为提交初审和送交征求意见距会议举行的法定日数。"] },
   fun review consult => (checkNumber (fun d => decide (30 ≤ d)) review).or
     (checkNumber (fun d => decide (30 ≤ d)) consult)⟩

@[legal_model] def countyDraft : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_019", "2018-12-29", 44, "4"⟩,
        "县、自治县、不设区的市、市辖区政府应当在本级人民代表大会会议举行的三十日前，将本级预算草案的初步方案提交本级人民代表大会常务委员会进行初步审查。"⟩
     methods := [.literal]
     conclusion := "县级政府向本级人大常委会提交至少提前30日。"
     scopeNote := "仅核本款初步方案的提前量，未核准间隔留待查证。"
     externalFacts := ["本款提交距会议举行的法定日数。"] },
   checkNumber fun d => decide (30 ≤ d)⟩

theorem draft_lead (d : Nat) :
    (centralDraft.expected (some d) = .established ↔ 45 ≤ d) ∧
    (provinceDraft.expected (some d) = .established ↔ 30 ≤ d) ∧
    (countyDraft.expected (some d) = .established ↔ 30 ≤ d) := by
  by_cases h : 45 ≤ d <;> by_cases k : 30 ≤ d <;>
    simp [centralDraft, provinceDraft, countyDraft, checkNumber, FactStatus.ofBool, h, k]

theorem city_alternative (d : Nat) (x : Option Nat) :
    (30 ≤ d → cityDraft.expected x (some d) = .established) ∧
    (d < 30 → cityDraft.expected (some d) none = .undetermined) ∧
    (cityDraft.expected (some d) (some d) = .negated ↔ d < 30) := by
  by_cases h : 30 ≤ d
  · simp [cityDraft, checkNumber, h, FactStatus.ofBool, Nat.not_lt.mpr h]
    have anyRight (y : FactStatus) : y.or .established = .established := by cases y <;> rfl
    exact ⟨anyRight _, by decide⟩
  · simp [cityDraft, checkNumber, h, FactStatus.ofBool, FactStatus.or, Nat.lt_of_not_ge h]

/-! 第52条。成对输出分别核验各段，互不代替。 -/

@[legal_model] def replies :
    LegalModel (Option Nat → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_019", "2018-12-29", 52, "1"⟩,
        "各级预算经本级人民代表大会批准后，本级政府财政部门应当在二十日内向本级各部门批复预算。各部门应当在接到本级政府财政部门批复的本部门预算后十五日内向所属各单位批复预算。"⟩
     methods := [.literal]
     conclusion := "财政批复从批准起算，部门批复从接到起算，各含末日。"
     scopeNote := "限同一预算依序批复，送达间隔不计入部门办理日数。"
     externalFacts := ["批准至财政批复、部门收到至向单位批复的法定日数。"] },
   fun a b => (checkNumber (fun d => decide (d ≤ 20)) a,
     checkNumber (fun d => decide (d ≤ 15)) b)⟩

@[legal_model] def centralTransfers :
    LegalModel (Option Nat → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_019", "2018-12-29", 52, "2"⟩,
        "中央对地方的一般性转移支付应当在全国人民代表大会批准预算后三十日内正式下达。中央对地方的专项转移支付应当在全国人民代表大会批准预算后九十日内正式下达。"⟩
     methods := [.literal]
     conclusion := "从全国人大批准起，一般性与专项分别含第30、90日。"
     scopeNote := "仅核正式下达的日数基准，第5款特殊安排另核。"
     externalFacts := ["中央一般性、专项分别从批准至正式下达的法定日数。"] },
   fun a b => (checkNumber (fun d => decide (d ≤ 30)) a,
     checkNumber (fun d => decide (d ≤ 90)) b)⟩

@[legal_model] def onward :
    LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_019", "2018-12-29", 52, "3"⟩,
        "省、自治区、直辖市政府接到中央一般性转移支付和专项转移支付后，应当在三十日内正式下达到本行政区域县级以上各级政府。"⟩
     methods := [.literal]
     conclusion := "省级接到中央转移支付起算，两类均含第30日。"
     scopeNote := "仅核正式下达的日数基准，第5款特殊安排另核。"
     externalFacts := ["接到至向辖区县级以上政府正式下达的法定日数。"] },
   checkNumber fun d => decide (d ≤ 30)⟩

@[legal_model] def localTransfers :
    LegalModel (Option Nat → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_019", "2018-12-29", 52, "4"⟩,
        "县级以上地方各级预算安排对下级政府的一般性转移支付和专项转移支付，应当分别在本级人民代表大会批准预算后的三十日和六十日内正式下达。"⟩
     methods := [.literal]
     conclusion := "从本级人大批准起，一般性与专项分别含第30、60日。"
     scopeNote := "仅核正式下达的日数基准，第5款特殊安排另核。"
     externalFacts := ["地方一般性、专项分别从批准至正式下达的法定日数。"] },
   fun a b => (checkNumber (fun d => decide (d ≤ 30)) a,
     checkNumber (fun d => decide (d ≤ 60)) b)⟩

theorem reply_limits (a b : Nat) :
    replies.expected (some a) (some b) = (.established, .established) ↔
      a ≤ 20 ∧ b ≤ 15 := by
  by_cases h : a ≤ 20 <;> by_cases k : b ≤ 15 <;>
    simp [replies, checkNumber, FactStatus.ofBool, h, k]

theorem transfer_limits (d : Nat) (x : Option Nat) :
    ((centralTransfers.expected (some d) x).1 = .established ↔ d ≤ 30) ∧
    ((centralTransfers.expected x (some d)).2 = .established ↔ d ≤ 90) ∧
    (onward.expected (some d) = .established ↔ d ≤ 30) ∧
    ((localTransfers.expected (some d) x).1 = .established ↔ d ≤ 30) ∧
    ((localTransfers.expected x (some d)).2 = .established ↔ d ≤ 60) := by
  by_cases h : d ≤ 30 <;> by_cases k : d ≤ 60 <;> by_cases l : d ≤ 90 <;>
    simp [centralTransfers, localTransfers, onward, checkNumber, FactStatus.ofBool, h, k, l]

theorem missing_interval (x : Option Nat) :
    centralDraft.expected none = .undetermined ∧ provinceDraft.expected none = .undetermined ∧
    countyDraft.expected none = .undetermined ∧ cityDraft.expected none none = .undetermined ∧
    (replies.expected none x).1 = .undetermined ∧ (replies.expected x none).2 = .undetermined ∧
    (centralTransfers.expected none x).1 = .undetermined ∧
    (centralTransfers.expected x none).2 = .undetermined ∧ onward.expected none = .undetermined ∧
    (localTransfers.expected none x).1 = .undetermined ∧
    (localTransfers.expected x none).2 = .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example : replies.expected (some 21) (some 14) = (.negated, .established) ∧
    replies.expected (some 19) (some 16) = (.established, .negated) ∧
    centralTransfers.expected (some 31) (some 89) = (.negated, .established) ∧
    localTransfers.expected (some 29) (some 61) = (.established, .negated) := by decide

/-- 两个独立问题：是否负及时下达义务而未及时下达、是否可采用分期或先预付后结算。 -/
@[legal_model] def specialTransfers :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_019", "2018-12-29", 52, "5"⟩,
        "对自然灾害等突发事件处理的转移支付，应当及时下达预算；对据实结算等特殊项目的转移支付，可以分期下达预算，或者先预付后结算。"⟩
     methods := [.literal]
     conclusion := "突发事件触发及时义务，特殊项目允许选择下达方式，两项可并存。"
     scopeNote := "不把及时改为固定天数，也不推断分期自动免除其他期限。"
     externalFacts := ["转移支付用于突发事件处理、及时下达、属于据实结算等特殊项目。"] },
   fun emergency timely special => (emergency.and timely.not, special)⟩

example : specialTransfers.expected .established .negated .established = (.established, .established) := by rfl

/-! 第69条第3至6款。调整初步方案按常委会会议倒推。 -/

@[legal_model] def centralRevision : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_019", "2018-12-29", 69, "3"⟩,
        "国务院财政部门应当在全国人民代表大会常务委员会举行会议审查和批准预算调整方案的三十日前，将预算调整初步方案送交全国人民代表大会财政经济委员会进行初步审查。"⟩
     methods := [.literal]
     conclusion := "中央财政部门向全国人大财经委提交至少提前30日。"
     scopeNote := "仅核本款初步方案的提前量，未核准间隔留待查证。"
     externalFacts := ["本款送交距常委会会议举行的法定日数。"] },
   checkNumber fun d => decide (30 ≤ d)⟩

@[legal_model] def provinceRevision : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_019", "2018-12-29", 69, "4"⟩,
        "省、自治区、直辖市政府财政部门应当在本级人民代表大会常务委员会举行会议审查和批准预算调整方案的三十日前，将预算调整初步方案送交本级人民代表大会有关专门委员会进行初步审查。"⟩
     methods := [.literal]
     conclusion := "省级财政部门向本级人大有关专门委员会提交至少提前30日。"
     scopeNote := "仅核本款初步方案的提前量，未核准间隔留待查证。"
     externalFacts := ["本款送交距常委会会议举行的法定日数。"] },
   checkNumber fun d => decide (30 ≤ d)⟩

@[legal_model] def cityRevision : LegalModel (Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_019", "2018-12-29", 69, "5"⟩,
        "设区的市、自治州政府财政部门应当在本级人民代表大会常务委员会举行会议审查和批准预算调整方案的三十日前，将预算调整初步方案送交本级人民代表大会有关专门委员会进行初步审查，或者送交本级人民代表大会常务委员会有关工作机构征求意见。"⟩
     methods := [.literal]
     conclusion := "初审与征求意见任一路径达到30日提前量即可。"
     scopeNote := "仅核本款初步方案的提前量，未核准间隔留待查证。"
     externalFacts := ["依次为提交初审和送交征求意见距常委会会议举行的法定日数。"] },
   fun review consult => (checkNumber (fun d => decide (30 ≤ d)) review).or
     (checkNumber (fun d => decide (30 ≤ d)) consult)⟩

@[legal_model] def countyRevision : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_019", "2018-12-29", 69, "6"⟩,
        "县、自治县、不设区的市、市辖区政府财政部门应当在本级人民代表大会常务委员会举行会议审查和批准预算调整方案的三十日前，将预算调整初步方案送交本级人民代表大会常务委员会有关工作机构征求意见。"⟩
     methods := [.literal]
     conclusion := "县级财政部门向本级人大常委会有关工作机构送交征求意见至少提前30日。"
     scopeNote := "仅核本款初步方案的提前量，未核准间隔留待查证。"
     externalFacts := ["本款送交距常委会会议举行的法定日数。"] },
   checkNumber fun d => decide (30 ≤ d)⟩

/-- 中央预算调整的提前量与年度草案不同。 -/
theorem revision_lead (d : Nat) :
    (centralRevision.expected (some d) = .established ↔ 30 ≤ d) ∧
    (provinceRevision.expected (some d) = .established ↔ 30 ≤ d) ∧
    (countyRevision.expected (some d) = .established ↔ 30 ≤ d) ∧
    (cityRevision.expected none (some d) = .established ↔ 30 ≤ d) ∧
    (cityRevision.expected (some d) none = .established ↔ 30 ≤ d) ∧
    (30 ≤ d → d < 45 → centralDraft.expected (some d) = .negated) := by
  by_cases h : 30 ≤ d <;> by_cases k : 45 ≤ d <;>
    simp [centralRevision, provinceRevision, countyRevision, cityRevision, centralDraft,
      checkNumber, FactStatus.ofBool, FactStatus.or, h, k] <;> omega

theorem revision_missing (d : Nat) (h : d < 30) :
    centralRevision.expected none = .undetermined ∧
    provinceRevision.expected none = .undetermined ∧
    countyRevision.expected none = .undetermined ∧
    cityRevision.expected none none = .undetermined ∧
    cityRevision.expected none (some d) = .undetermined := by
  simp [centralRevision, provinceRevision, countyRevision, cityRevision,
    checkNumber, Nat.not_le.mpr h, FactStatus.ofBool, FactStatus.or]

-- 相同日数常对应不同机关和事件。逐一锁定款次，防止错引到决算或年度草案。
example :
    [centralDraft.reading.source, provinceDraft.reading.source, cityDraft.reading.source,
     countyDraft.reading.source, replies.reading.source, centralTransfers.reading.source,
     onward.reading.source, localTransfers.reading.source, specialTransfers.reading.source,
     centralRevision.reading.source, provinceRevision.reading.source,
     cityRevision.reading.source, countyRevision.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(44, "1"), (44, "2"), (44, "3"), (44, "4"),
     (52, "1"), (52, "2"), (52, "3"), (52, "4"), (52, "5"),
     (69, "3"), (69, "4"), (69, "5"), (69, "6")] := by decide

/-! 预备费与地方债。 -/

@[legal_model] def reserve : LegalModel (Nat → Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_019", "2018-12-29", 40, "1"⟩,
        "各级一般公共预算应当按照本级一般公共预算支出额的百分之一至百分之三设置预备费"⟩
     methods := [.literal]
     conclusion := "至连接闭区间两端，按本级一般公共预算支出额交叉相乘，不舍入。"
     scopeNote := "零支出无法计算比例，保留未决。未核用途。"
     externalFacts := ["本级支出额、设置的预备费，单位为分。"] },
   fun total amount =>
     if total = 0 then .undetermined
     else .ofBool (decide (total ≤ 100 * amount ∧ 100 * amount ≤ 3 * total))⟩

theorem reserve_range (t a : Nat) :
    (reserve.expected t a = .established ↔ 0 < t ∧ t ≤ 100 * a ∧ 100 * a ≤ 3 * t) ∧
    (reserve.expected t a = .undetermined ↔ t = 0) := by
  simp only [reserve, FactStatus.ofBool]
  split <;> simp_all <;> split <;> simp_all <;> omega

theorem reserve_edges (n : Nat) (h : 0 < n) :
    reserve.expected (100*n) (n-1) = .negated ∧
    reserve.expected (100*n) n = .established ∧
    reserve.expected (100*n) (n+1) = .established ∧
    reserve.expected (100*n) (3*n-1) = .established ∧
    reserve.expected (100*n) (3*n) = .established ∧
    reserve.expected (100*n) (3*n+1) = .negated := by
  have inside (a : Nat) (l : n ≤ a) (u : a ≤ 3*n) :
      reserve.expected (100*n) a = .established := (reserve_range _ _).1.mpr (by omega)
  have outside (a : Nat) (ho : a < n ∨ 3*n < a) :
      reserve.expected (100*n) a = .negated := by
    have ⟨he, hu⟩ := reserve_range (100*n) a
    cases hx : reserve.expected (100*n) a <;> simp_all <;> omega
  exact ⟨outside _ (by omega), inside _ (by omega) (by omega),
    inside _ (by omega) (by omega), inside _ (by omega) (by omega),
    inside _ (by omega) (by omega), outside _ (by omega)⟩

/-- 已核实为经批准省级预算中必需建设投资的地方政府债券。金额为举借后余额和本地区限额。
审查的是同一笔拟用款，公益性资本支出与经常性支出同时被肯定表示分类证据冲突。 -/
@[legal_model] structure Bond where
  balance : Nat
  ceiling : Nat
  plan : FactStatus
  stableSource : FactStatus
  publicCapital : FactStatus
  recurrent : FactStatus

@[legal_model] def borrowing : LegalModel (Bond → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_019", "2018-12-29", 35, "2"⟩,
        "经国务院批准的省、自治区、直辖市的预算中必需的建设投资的部分资金，可以在国务院确定的限额内，通过发行地方政府债券举借债务的方式筹措。举借债务的规模，由国务院报全国人民代表大会或者全国人民代表大会常务委员会批准。省、自治区、直辖市依照国务院下达的限额举借的债务，列入本级预算调整方案，报本级人民代表大会常务委员会批准。举借的债务应当有偿还计划和稳定的偿还资金来源，只能用于公益性资本支出，不得用于经常性支出。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.pending "budget-regulations-2020" "中华人民共和国预算法实施条例", "2020-10-01", 43, "2"⟩,
        "各省、自治区、直辖市的政府债务余额不得突破国务院批准的限额。"⟩,
       .companionNorm, "以本地区债务余额核限。"⟩]
     conclusion := "余额可等于限额，偿还计划与稳定来源缺一不可。用途须属公益性资本支出且排除经常性支出。"
     scopeNote := "限额、偿还和用途的联合检验，不判断举债规模审批和列入调整方案手续。"
     externalFacts := ["同一省级政府债务余额、批准限额、偿还安排和同一用途分类。"] },
   fun b =>
     if b.publicCapital = .established ∧ b.recurrent = .established then .undetermined
     else FactStatus.all [.ofBool (decide (b.balance ≤ b.ceiling)), b.plan, b.stableSource,
       b.publicCapital, b.recurrent.not]⟩

theorem borrowing_iff (b : Bond) :
    borrowing.expected b = .established ↔
      b.balance ≤ b.ceiling ∧ b.plan = .established ∧ b.stableSource = .established ∧
      b.publicCapital = .established ∧ b.recurrent = .negated := by
  have hn (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp only [borrowing]
  split
  · simp_all
  · by_cases h : b.balance ≤ b.ceiling <;>
      simp [FactStatus.all, FactStatus.and_eq_established_iff, h, FactStatus.ofBool, hn]

theorem ceiling_edges (n : Nat) (p s : FactStatus) :
    borrowing.expected ⟨n, n, .established, .established, .established, .negated⟩ = .established ∧
    borrowing.expected ⟨n+1, n, p, s, .established, .negated⟩ = .negated ∧
    borrowing.expected ⟨n, n, p, s, .established, .established⟩ = .undetermined := by
  simp [show ¬ n+1 ≤ n by omega, borrowing, FactStatus.all, FactStatus.and, FactStatus.not, FactStatus.ofBool]

/-! 一般公共预算执行。收入两数均已剔除转移性收入和政府债务收入。-/

/-- 逐分核查完整分配表。两个金额分别为用于冲减赤字、补充预算稳定调节基金的部分。-/
@[legal_model] def excessUse : LegalModel (Nat → Nat → Nat → Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_019", "2018-12-29", 66, "1"⟩,
        "各级一般公共预算年度执行中有超收收入的，只能用于冲减赤字或者补充预算稳定调节基金。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.pending "budget-regulations-2020" "中华人民共和国预算法实施条例", "2020-10-01", 78, "1"⟩,
        "预算法第六十六条第一款所称超收收入，是指年度本级一般公共预算收入的实际完成数超过经本级人民代表大会或者其常务委员会批准的预算收入数的部分。"⟩,
         .companionNorm, "按实际完成数超过批准数的部分计。"⟩,
       ⟨⟨⟨.pending "budget-regulations-2020" "中华人民共和国预算法实施条例", "2020-10-01", 78, "3"⟩,
        "前两款所称实际完成数和预算收入数，不包括转移性收入和政府债务收入。"⟩,
         .companionNorm, "两数同口径。"⟩]
     conclusion := "只有正差额才核用途。完整去向中两项合计须覆盖全部超收。"
     scopeNote := "按每分分别归类，不判分配时点。无超收或重复计量致合计超额时不判。"
     externalFacts := ["批准数、实际完成数和两项互不重复的用途金额。"] },
   fun budget actual offset fund =>
     if budget < actual ∧ budget + offset + fund ≤ actual then
       .ofBool (decide (budget + offset + fund = actual))
     else .undetermined⟩

theorem excess_partition (b a o f : Nat) :
    (excessUse.expected b a o f = .established ↔ b < a ∧ b + o + f = a) ∧
    (excessUse.expected b a o f = .negated ↔ b + o + f < a) := by
  simp only [excessUse, FactStatus.ofBool]
  split <;> try split
  all_goals simp_all <;> omega

/-- 仅判省级短收增列赤字的许可前提。-/
@[legal_model] def addDeficit :
    LegalModel (Nat → Nat → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_019", "2018-12-29", 66, "3"⟩,
        "省、自治区、直辖市一般公共预算年度执行中出现短收，通过调入预算稳定调节基金、减少支出等方式仍不能实现收支平衡的，省、自治区、直辖市政府报本级人民代表大会或者其常务委员会批准，可以增列赤字，报国务院财政部门备案，并应当在下一年度预算中予以弥补。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.pending "budget-regulations-2020" "中华人民共和国预算法实施条例", "2020-10-01", 78, "2"⟩,
        "预算法第六十六条第三款所称短收，是指年度本级一般公共预算收入的实际完成数小于经本级人民代表大会或者其常务委员会批准的预算收入数的情形。"⟩,
         .companionNorm, "仅严格小于才属短收。"⟩,
       ⟨⟨⟨.pending "budget-regulations-2020" "中华人民共和国预算法实施条例", "2020-10-01", 78, "3"⟩,
        "前两款所称实际完成数和预算收入数，不包括转移性收入和政府债务收入。"⟩,
         .companionNorm, "比较前扣除两类收入。"⟩]
     conclusion := "省级短收且采取措施仍不平衡，报本级人大或其常委会批准后才可增列。"
     scopeNote := "备案与次年弥补是后续要求，未作为许可前提。"
     externalFacts := ["批准数、实际完成数、采取措施仍失衡、本级人大批准、其常委会批准。"] },
   fun budget actual unresolved congress standing =>
     (FactStatus.ofBool (decide (actual < budget))).and (unresolved.and (congress.or standing))⟩

theorem deficit_iff (b a : Nat) (u c s : FactStatus) :
    addDeficit.expected b a u c s = .established ↔ a < b ∧ u = .established ∧
      (c = .established ∨ s = .established) := by
  have ho (x y : FactStatus) :
      x.or y = .established ↔ x = .established ∨ y = .established := by
    cases x <;> cases y <;> decide
  by_cases h : a < b <;> simp [addDeficit, FactStatus.and_eq_established_iff, h, FactStatus.ofBool, ho]

theorem revenue_edges (n : Nat) :
    addDeficit.expected (n+1) n .established .negated .established = .established ∧
    addDeficit.expected n n .established .established .negated = .negated ∧
    excessUse.expected n n 0 0 = .undetermined ∧
    excessUse.expected n (n+1) 0 0 = .negated ∧
    excessUse.expected n (n+1) 0 1 = .established := by
  simp [addDeficit, excessUse, FactStatus.ofBool, FactStatus.and, FactStatus.or]

/-! 已批准预算执行中的调整。逐项输入“需要”而非执行数与预算数的简单差额。 -/

/-- 总支出增减、调入稳定调节基金、调减重点支出、增加举债四种需要。 -/
@[legal_model, legal_non_action] inductive Ground where
  | total | fund | priority | debt
  deriving DecidableEq

@[legal_model] def grounds : LegalModel (List Ground) :=
  ⟨{ source := ⟨⟨.registered "cn_05_019", "2018-12-29", 67, "1"⟩,
        "经全国人民代表大会批准的中央预算和经地方各级人民代表大会批准的地方各级预算，在执行中出现下列情况之一的，应当进行预算调整："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_05_019", "2018-12-29", 67, "1.1"⟩,
        "（一）需要增加或者减少预算总支出的；"⟩, .relatedProvision, "总支出两个方向均计。"⟩,
       ⟨⟨⟨.registered "cn_05_019", "2018-12-29", 67, "1.2"⟩,
        "（二）需要调入预算稳定调节基金的；"⟩, .relatedProvision, "限调入。"⟩,
       ⟨⟨⟨.registered "cn_05_019", "2018-12-29", 67, "1.3"⟩,
        "（三）需要调减预算安排的重点支出数额的；"⟩, .relatedProvision, "限调减。"⟩,
       ⟨⟨⟨.registered "cn_05_019", "2018-12-29", 67, "1.4"⟩,
        "（四）需要增加举借债务数额的。"⟩, .relatedProvision, "限增加。"⟩]
     conclusion := "各项分别可触发调整，允许同时出现。"
     scopeNote := "仅列本条法定事由。" },
   [.total, .fund, .priority, .debt]⟩

@[legal_model] def groundsMapping : LegalModel.EnumerationMapping grounds where
  entries := [("需要增加或者减少预算总支出的", [.total]),
    ("需要调入预算稳定调节基金的", [.fund]),
    ("需要调减预算安排的重点支出数额的", [.priority]),
    ("需要增加举借债务数额的", [.debt])]

@[legal_model] def adjustment : LegalModel ((Ground → FactStatus) → FactStatus) :=
  ⟨{ source := grounds.reading.source
     methods := [.literal]
     supporting := grounds.reading.supporting
     conclusion := "任一独立事由成立即须调整。全部否定才排除本条触发。"
     scopeNote := "总支出变化先排除依法不属调整的部分。"
     externalFacts := ["已批准预算执行中逐项核实的调整需要。"] },
   fun need => grounds.expected.foldr (fun g acc => (need g).or acc) .negated⟩

theorem adjustment_iff (f : Ground → FactStatus) :
    adjustment.expected f = .established ↔ f .total = .established ∨
      f .fund = .established ∨ f .priority = .established ∨ f .debt = .established := by
  have ho (x y : FactStatus) :
      x.or y = .established ↔ x = .established ∨ y = .established := by
    cases x <;> cases y <;> decide
  simp [adjustment, grounds, ho]

/-- 限地方政府。第一项事实已包含上级增加专项转移支付与该笔支出变化间的因果关系。 -/
@[legal_model] def exceptionApplies : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_019", "2018-12-29", 71, "1"⟩,
        "在预算执行中，地方各级政府因上级政府增加不需要本级政府提供配套资金的专项转移支付而引起的预算支出变化，不属于预算调整。"⟩
     methods := [.literal]
     conclusion := "上级增加专项转移支付导致变化且本级无须配套才命中例外。"
     scopeNote := "只核该笔变化，不免除报告义务。"
     externalFacts := ["该笔支出变化源于上级增加专项转移支付、本级须配套。"] },
   fun caused matching => caused.and matching.not⟩

/-- 把待核的一笔总支出变动与其余独立需要合并。 -/
@[legal_model] def localAdjustment :
    LegalModel (FactStatus → FactStatus → FactStatus → (Ground → FactStatus) → FactStatus) :=
  ⟨{ source := exceptionApplies.reading.source
     methods := [.systematic]
     supporting := [⟨grounds.reading.source, .relatedProvision, "其余独立需要仍按第67条判断。"⟩]
     conclusion := "仅从候选总支出调整中扣除例外所及的变化。"
     scopeNote := "限地方已批准预算执行中同一笔已发生的支出变化，另有需要单列。"
     externalFacts := ["该笔是否涉及总支出增减、专项增加因果、本级配套要求、其余独立需要。"] },
   fun change caused matching other =>
     adjustment.expected fun g => match g with
       | .total => (other .total).or (change.and (exceptionApplies.expected caused matching).not)
       | _ => other g⟩

theorem transfer_exception (f : Ground → FactStatus) (x : FactStatus) :
    localAdjustment.expected x .established .negated f = adjustment.expected f := by
  have h : (fun g : Ground => match g with
      | .total => (f .total).or (x.and (exceptionApplies.expected .established .negated).not)
      | _ => f g) = f := by
    funext g
    cases g <;> cases x <;> cases hf : f .total <;> rfl
  exact congrArg adjustment.expected h

theorem matching_matters (m : FactStatus) :
    localAdjustment.expected .established .established m (fun _ => .negated) = m ∧
    localAdjustment.expected .established .established m
      (fun g => if g = .debt then .established else .negated) = .established := by
  cases m <;> decide

/-! 第69条。应急支出与正式调整分开判断。 -/

/-- 预算归属，决定应核对哪一个批准机关。 -/
@[legal_model, legal_non_action] inductive BudgetLevel where
  | central | countyOrAbove | township
  deriving DecidableEq

@[legal_model] def levels : LegalModel (List BudgetLevel) :=
  ⟨{ source := ⟨⟨.registered "cn_05_019", "2018-12-29", 69, "7"⟩,
        "中央预算的调整方案应当提请全国人民代表大会常务委员会审查和批准。县级以上地方各级预算的调整方案应当提请本级人民代表大会常务委员会审查和批准；乡、民族乡、镇预算的调整方案应当提请本级人民代表大会审查和批准。"⟩
     methods := [.literal]
     conclusion := "按预算归属分中央、县级以上地方和乡级。"
     scopeNote := "仅对调整方案分类。" },
   [.central, .countyOrAbove, .township]⟩

@[legal_model] def levelMapping : LegalModel.EnumerationMapping levels where
  entries := [("中央预算", [.central]), ("县级以上地方各级预算", [.countyOrAbove]),
    ("乡、民族乡、镇预算", [.township])]

/-- 核对已触发调整且仍缺少批准。三项批准事实均针对所查方案，错送不能代替有权机关批准。 -/
@[legal_model] def blocked :
    LegalModel (BudgetLevel → (Ground → FactStatus) → FactStatus → FactStatus →
      FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_019", "2018-12-29", 69, "7"⟩,
        "中央预算的调整方案应当提请全国人民代表大会常务委员会审查和批准。县级以上地方各级预算的调整方案应当提请本级人民代表大会常务委员会审查和批准；乡、民族乡、镇预算的调整方案应当提请本级人民代表大会审查和批准。未经批准，不得调整预算。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨grounds.reading.source, .relatedProvision, "按独立需要核定应否调整。"⟩]
     conclusion := "中央查全国人大常委会，县级以上地方查本级人大常委会，乡级查本级人大。"
     scopeNote := "否定仅排除需要调整且未获批准的组合，不证明手续完备。"
     externalFacts := ["预算归属、排除例外后的需要、全国人大常委会、地方本级人大常委会、地方本级人大各自的批准事实。"] },
   fun level f national standing congress =>
     (adjustment.expected f).and (match level with
       | .central => national
       | .countyOrAbove => standing
       | .township => congress).not⟩

theorem approval_routes (f : Ground → FactStatus) (n s c : FactStatus)
    (h : adjustment.expected f = .established) :
    blocked.expected .central f n s c = n.not ∧
    blocked.expected .countyOrAbove f n s c = s.not ∧
    blocked.expected .township f n s c = c.not := by
  simp [blocked, h, FactStatus.established_and]

/-- 限突发事件必须及时增支。输入先动支预备费、预备费不足、该笔增支的调整事由。 -/
@[legal_model] def emergency :
    LegalModel (FactStatus → FactStatus → (Ground → FactStatus) → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_019", "2018-12-29", 69, "2"⟩,
        "在预算执行中，由于发生自然灾害等突发事件，必须及时增加预算支出的，应当先动支预备费；预备费不足支出的，各级政府可以先安排支出，属于预算调整的，列入预算调整方案。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨grounds.reading.source, .relatedProvision, "属于调整的仍列入方案。"⟩]
     conclusion := "先动支且不足时可先安排支出。对此路径分别输出可先安排、可先安排且须列入方案。"
     scopeNote := "只核本款顺序，未走该路径时第67条仍独立适用。"
     externalFacts := ["是否先动支、是否不足及该笔增支的独立调整事由。"] },
   fun first shortfall f =>
     let early := first.and shortfall
     (early, early.and (adjustment.expected f))⟩

theorem emergency_still_blocked (f : Ground → FactStatus) (n c : FactStatus)
    (h : f .total = .established) :
    emergency.expected .established .established f = (.established, .established) ∧
    blocked.expected .countyOrAbove f n .negated c = .established := by
  have ha := (adjustment_iff f).mpr (Or.inl h)
  simp [emergency, blocked, ha, FactStatus.and, FactStatus.not]

example : emergency.expected .negated .established (fun _ => .established) =
    (.negated, .negated) := by decide

end CnLaw.Semantics.Budget.Process
