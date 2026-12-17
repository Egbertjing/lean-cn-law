import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《网络数据安全管理条例》第五十五条至第五十八条：法律责任的分档与转致

本模块属于数据合规专题，对条例第八章第五十五条至第五十八条作结构建模：第五十五至五十七条
按“（条号，款号）”各自列举的直接处罚条款、单位两档罚款的上下限（精确整数“分”），以及
“不在第五十五至五十七条列举中”的有效条款边界说明。

规范依据（语料与国家法律法规数据库文本逐字核对）：
1. 《网络数据安全管理条例》（国务院令第 790 号，2024-09-24 公布，2025-01-01 施行，
   已入库 `network_data_security_regulation`）第五十五条至第五十八条；
2. 《个人信息保护法》（2021-11-01 施行，`cn_05_064`）第六十六条第二款。

语义与范围边界：
- 仅在（条号，款号）属于条例第一至六十四条有效条款坐标时给出归属结果（无效坐标 fail-closed 返回 `none`）。
- `notListedIn55to57` 仅表示该有效条文不在第五十五至五十七条直接列举范围内，并不等同于一概按第五十八条转致处罚：
  其中属于网络数据处理者义务/禁止性规范的条款（如第三十条第一款、第三十五条、第三十七至三十九条等）
  在违反时依第五十八条转致上位法追究法律责任；而倡导性条款（如第二十九条第三款、第四十条第四款）、
  国家机关/协调机制职责条款（如第二十九条第一款、第三十四条，国家机关不履职依第六十条处理）、
  国际条约衔接条款（第三十六条）以及第八章、第九章自身条文均不适用第五十八条处罚。
- 本模块仅建模单位罚款分档与条款归属；第五十五条至第五十七条及个保法第六十六条第二款所涉
  对直接负责的主管人员和其他直接责任人员的罚款及任职禁止、第五十九条（行政处罚从轻、减轻或不予处罚）
  以及上位法具体罚则竞合均不在本模块建模范围内。

零 sorry、零 native_decide、零自定义公理。
-/

namespace CnLaw.Semantics.DataExport.Liability

open CnLaw

/-- 条例中的条款位置：(条号, 款号)。 -/
@[legal_auxiliary "条款位置索引，本身不含法律判断。"] abbrev Clause := Nat × Nat

/-- 条例（全 64 条）各条的法定款数（据已入库语料 `network_data_security_regulation` 逐条核对）。 -/
@[legal_auxiliary "条例条文有效款数索引，用于界定合法条号与款号范围。"]
def paragraphCount (a : Nat) : Nat :=
  if a == 0 || a > 64 then 0
  else match a with
    | 2 | 12 | 29 | 30 | 51 | 63 => 3
    | 8 | 11 | 16 | 21 | 22 | 25 | 31 | 43 | 50 | 52 => 2
    | 33 | 40 | 47 => 4
    | _ => 1

/-- 是否属于条例第一至六十四条的有效（条号，款号）坐标。 -/
@[legal_model] def validClause (c : Clause) : Bool :=
  1 ≤ c.1 && c.1 ≤ 64 && 1 ≤ c.2 && c.2 ≤ paragraphCount c.1

/-- 条例有效条款在第五十五至五十八条架构下的列举归属结果：
`art55`/`art56`/`art57` 为相应条文直接列举处罚；`notListedIn55to57` 为不在第五十五至五十七条列举中的有效条款。
无效（条号，款号）坐标由判定函数返回 `none`（fail-closed）。 -/
@[legal_model, legal_non_action] inductive Allocation where
  | art55
  | art56
  | art57
  | notListedIn55to57
  deriving DecidableEq, Repr

/-- 第五十五条明文列举的被处罚条款（第四十条仅第一款和第二款）。 -/
@[legal_model] def art55Targets : List Clause :=
  [(12, 1), (12, 2), (12, 3),
   (16, 1), (16, 2),
   (17, 1), (18, 1), (19, 1), (20, 1),
   (22, 1), (22, 2),
   (40, 1), (40, 2),
   (41, 1), (42, 1)]

/-- 第五十六条明文列举的被处罚条款。 -/
@[legal_model] def art56Targets : List Clause := [(13, 1)]

/-- 第五十七条明文列举的被处罚条款（第二十九条仅第二款、第三十条仅第二款和第三款）。 -/
@[legal_model] def art57Targets : List Clause :=
  [(29, 2), (30, 2), (30, 3), (31, 1), (31, 2), (32, 1)]

/-- 第五章“网络数据跨境安全管理”的条款（第三十四至三十九条各一款）。 -/
@[legal_auxiliary "条款区间，本身不含法律判断。"] def crossBorderChapter : List Clause :=
  [(34, 1), (35, 1), (36, 1), (37, 1), (38, 1), (39, 1)]

/-- 单位一档罚款：单位为精确整数“分”（`Nat`）。`none` 表示无明示下限或该档对单位没有罚款；`optional` 表示“可以并处”。
直接负责的主管人员和其他直接责任人员罚款不在本模型范围内。 -/
@[legal_model] structure FineBand where
  lo : Option Nat
  hi : Option Nat
  optional : Bool
  deriving DecidableEq, Repr

/-- 第五十五条第一档：责令改正、警告、没收违法所得，未规定单位罚款。 -/
@[legal_model] def art55Base : FineBand := ⟨none, none, false⟩
/-- 第五十五条第二档：拒不改正或者情节严重的，对单位处 100 万元（100,000,000 分）以下罚款（须为正数金额）。 -/
@[legal_model] def art55Aggravated : FineBand := ⟨none, some 100_000_000, false⟩
/-- 第五十六条第一档：对单位可以并处 10 万元（10,000,000 分）以上 100 万元（100,000,000 分）以下罚款。 -/
@[legal_model] def art56Base : FineBand := ⟨some 10_000_000, some 100_000_000, true⟩
/-- 第五十六条第二档：拒不改正或者情节严重的，对单位处 100 万元（100,000,000 分）以上 1000 万元（1,000,000,000 分）以下罚款。 -/
@[legal_model] def art56Aggravated : FineBand := ⟨some 100_000_000, some 1_000_000_000, false⟩
/-- 第五十七条第一档：对单位可以并处 5 万元（5,000,000 分）以上 50 万元（50,000,000 分）以下罚款。 -/
@[legal_model] def art57Base : FineBand := ⟨some 5_000_000, some 50_000_000, true⟩
/-- 第五十七条第二档：拒不改正或者造成大量数据泄露等严重后果的，对单位处 50 万元（50,000,000 分）以上 200 万元（200,000,000 分）以下罚款。 -/
@[legal_model] def art57Aggravated : FineBand := ⟨some 50_000_000, some 200_000_000, false⟩

/-- 处罚金额（分）是否落在一档之内。该档没有单位罚款时返回 `false`；
无明示下限但有上限（如第五十五条第二档“100 万元以下”）时须为正数金额（`0 < x ≤ hi`），`0` 分不满足强制罚款。 -/
@[legal_model] def inBand (b : FineBand) (x : Nat) : Bool :=
  match b.hi with
  | none => false
  | some hi =>
    (match b.lo with | none => decide (0 < x) | some lo => decide (lo ≤ x)) && decide (x ≤ hi)

/-- 条例第五十五条。 -/
@[legal_source] def srcArt55 : LawSource.SourceText where
  provision := ⟨.registered "network_data_security_regulation", "2024-09-24", ArticleId.ordinary 55, "1"⟩
  quotation := "第五十五条　违反本条例第十二条、第十六条至第二十条、第二十二条、第四十条第一款和第二款、第四十一条、第四十二条规定的，由网信、电信、公安等主管部门依据各自职责责令改正，给予警告，没收违法所得；拒不改正或者情节严重的，处100万元以下罚款，并可以责令暂停相关业务、停业整顿、吊销相关业务许可证或者吊销营业执照，对直接负责的主管人员和其他直接责任人员可以处1万元以上10万元以下罚款。"

/-- 条例第五十六条。 -/
@[legal_source] def srcArt56 : LawSource.SourceText where
  provision := ⟨.registered "network_data_security_regulation", "2024-09-24", ArticleId.ordinary 56, "1"⟩
  quotation := "第五十六条　违反本条例第十三条规定的，由网信、电信、公安、国家安全等主管部门依据各自职责责令改正，给予警告，可以并处10万元以上100万元以下罚款，对直接负责的主管人员和其他直接责任人员可以处1万元以上10万元以下罚款；拒不改正或者情节严重的，处100万元以上1000万元以下罚款，并可以责令暂停相关业务、停业整顿、吊销相关业务许可证或者吊销营业执照，对直接负责的主管人员和其他直接责任人员处10万元以上100万元以下罚款。"

/-- 条例第五十七条。 -/
@[legal_source] def srcArt57 : LawSource.SourceText where
  provision := ⟨.registered "network_data_security_regulation", "2024-09-24", ArticleId.ordinary 57, "1"⟩
  quotation := "第五十七条　违反本条例第二十九条第二款、第三十条第二款和第三款、第三十一条、第三十二条规定的，由网信、电信、公安等主管部门依据各自职责责令改正，给予警告，可以并处5万元以上50万元以下罚款，对直接负责的主管人员和其他直接责任人员可以处1万元以上10万元以下罚款；拒不改正或者造成大量数据泄露等严重后果的，处50万元以上200万元以下罚款，并可以责令暂停相关业务、停业整顿、吊销相关业务许可证或者吊销营业执照，对直接负责的主管人员和其他直接责任人员处5万元以上20万元以下罚款。"

/-- 条例第五十八条。 -/
@[legal_source] def srcArt58 : LawSource.SourceText where
  provision := ⟨.registered "network_data_security_regulation", "2024-09-24", ArticleId.ordinary 58, "1"⟩
  quotation := "第五十八条　违反本条例其他有关规定的，由有关主管部门依照《中华人民共和国网络安全法》、《中华人民共和国数据安全法》、《中华人民共和国个人信息保护法》等法律的有关规定追究法律责任。"

/-- 个保法第六十六条第二款：情节严重情形下的单位罚款上限。 -/
@[legal_source] def srcPipl66p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_064", "2021-11-01", ArticleId.ordinary 66, "2"⟩
  quotation := "有前款规定的违法行为，情节严重的，由省级以上履行个人信息保护职责的部门责令改正，没收违法所得，并处五千万元以下或者上一年度营业额百分之五以下罚款，并可以责令暂停相关业务或者停业整顿、通报有关主管部门吊销相关业务许可或者吊销营业执照；对直接负责的主管人员和其他直接责任人员处十万元以上一百万元以下罚款，并可以决定禁止其在一定期限内担任相关企业的董事、监事、高级管理人员和个人信息保护负责人。"

/-- 第五十五条至第五十七条按（条号，款号）划分直接处罚列举归属，无效坐标 fail-closed 返回 `none`。 -/
@[legal_model] def liabilityRule : LegalModel (Clause → Option Allocation) :=
  ⟨{ source := srcArt55
     methods := [.literal, .systematic]
     supporting := [
       ⟨srcArt56, .relatedProvision, "同章第五十六条规定违反第十三条的处罚对象与两档罚款。"⟩,
       ⟨srcArt57, .relatedProvision, "同章第五十七条规定违反第二十九条第二款、第三十条第二款和第三款、第三十一、三十二条的处罚对象与两档罚款。"⟩,
       ⟨srcArt58, .relatedProvision, "同章第五十八条规定违反本条例其他有关规定的法律责任转致：其中属于网络数据处理者义务或禁止性规范的条款（如第三十条第一款、第三十五条、第三十七至三十九条等）在违反时依本条转致上位法；倡导性条款、国家机关职责条款、国际条约衔接条款及法律责任/附则条文不在此限。"⟩]
     conclusion := "有效（条号，款号）坐标中：第五十五条直接处罚第十二、十六至二十、二十二、四十条第一款和第二款、四十一、四十二条；第五十六条直接处罚第十三条；第五十七条直接处罚第二十九条第二款、第三十条第二款和第三款、第三十一、三十二条；其余有效条款不在第五十五至五十七条列举中（`notListedIn55to57`），其中属义务/禁止性规范的条款违反时依第五十八条转致上位法。无效条号或款号返回 `none`。"
     assumptions := ["输入为（条号，款号）二元组；`validClause` 按已入库条例全 64 条核对有效范围（款号自 1 起计）。"]
     scopeNote := "只判定是否落入第五十五至五十七条直接列举或属于未列举有效条款；对未列举条款中何者构成义务/禁止性规范并依第五十八条转致、何者属倡导性条款（第二十九条第三款、第四十条第四款）或机关职责（第二十九条第一款、第三十四条，适用第六十条）须结合条文性质判断；主管人员罚款、第五十九条以及上位法具体罚则适用均不在本模型范围内。"
     externalFacts := ["待判断的条例（条号，款号）及具体行为是否构成违反义务/禁止性规范。"] },
   fun c =>
     if !validClause c then none
     else if c ∈ art55Targets then some .art55
     else if c ∈ art56Targets then some .art56
     else if c ∈ art57Targets then some .art57
     else some .notListedIn55to57⟩

/-- 四类列举归属结果的原文词项与构造子映射。 -/
@[legal_model] def allocationScope : LegalModel (List Allocation) :=
  ⟨liabilityRule.reading, [.art55, .art56, .art57, .notListedIn55to57]⟩

@[legal_model] def allocationMapping : LegalModel.EnumerationMapping allocationScope :=
  { entries := [("第五十五条", [.art55]),
                ("第五十六条", [.art56]),
                ("第五十七条", [.art57]),
                ("其他有关规定", [.notListedIn55to57])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第五十五条单位罚款分档模型（`aggravated = false` 为第一档无罚款，`true` 为第二档 100 万元以下）。 -/
@[legal_model] def art55FineRule : LegalModel (Bool → Nat → Bool) :=
  ⟨{ source := srcArt55
     methods := [.literal]
     supporting := []
     conclusion := "第五十五条第一档对单位不设罚款；拒不改正或者情节严重的第二档对单位处 100 万元（100,000,000 分）以下罚款（`0 < x ≤ 100,000,000`）。"
     assumptions := ["输入布尔值表示是否构成“拒不改正或者情节严重”，金额单位为精确整数“分”。"]
     scopeNote := "仅建模第五十五条的单位罚款区间；对直接负责的主管人员和其他直接责任人员（1 万元以上 10 万元以下）的罚款不在本模型范围内。"
     externalFacts := ["是否构成拒不改正或者情节严重、拟处单位罚款金额（分）。"] },
   fun aggravated x => inBand (if aggravated then art55Aggravated else art55Base) x⟩

/-- 第五十六条单位罚款分档模型（第一档 10 万至 100 万元，第二档 100 万至 1000 万元）。 -/
@[legal_model] def art56FineRule : LegalModel (Bool → Nat → Bool) :=
  ⟨{ source := srcArt56
     methods := [.literal]
     supporting := []
     conclusion := "第五十六条第一档对单位可以并处 10 万元至 100 万元罚款；拒不改正或者情节严重的第二档处 100 万元至 1000 万元罚款。"
     assumptions := ["输入布尔值表示是否构成“拒不改正或者情节严重”，金额单位为精确整数“分”。"]
     scopeNote := "仅建模第五十六条的单位罚款区间；对直接负责的主管人员和其他直接责任人员的两档罚款不在本模型范围内。"
     externalFacts := ["是否构成拒不改正或者情节严重、拟处单位罚款金额（分）。"] },
   fun aggravated x => inBand (if aggravated then art56Aggravated else art56Base) x⟩

/-- 第五十七条单位罚款分档模型（第一档 5 万至 50 万元，第二档 50 万至 200 万元）。 -/
@[legal_model] def art57FineRule : LegalModel (Bool → Nat → Bool) :=
  ⟨{ source := srcArt57
     methods := [.literal]
     supporting := []
     conclusion := "第五十七条第一档对单位可以并处 5 万元至 50 万元罚款；拒不改正或者造成大量数据泄露等严重后果的第二档处 50 万元至 200 万元罚款。"
     assumptions := ["输入布尔值表示是否构成“拒不改正或者造成大量数据泄露等严重后果”，金额单位为精确整数“分”。"]
     scopeNote := "仅建模第五十七条的单位罚款区间；对直接负责的主管人员和其他直接责任人员的两档罚款不在本模型范围内。"
     externalFacts := ["是否构成拒不改正或者严重后果、拟处单位罚款金额（分）。"] },
   fun aggravated x => inBand (if aggravated then art57Aggravated else art57Base) x⟩

/-- 个保法第六十六条第二款：情节严重的，处五千万元（5,000,000,000 分）以下或者上一年度营业额百分之五以下罚款。 -/
@[legal_model] def pipl66SeriousCap : Nat := 5_000_000_000

/-- 个保法第六十六条第二款情节严重情形下的单位定额罚款上限模型。 -/
@[legal_model] def pipl66SeriousRule : LegalModel Nat :=
  ⟨{ source := srcPipl66p2
     methods := [.literal]
     supporting := [⟨srcArt58, .companionNorm, "条例第五十八条将未列举的义务/禁止性条款违法责任转致网络安全法、数据安全法、个人信息保护法等法律。"⟩]
     conclusion := "个保法第六十六条第二款对情节严重违法行为规定单位定额罚款上限为五千万元（5,000,000,000 分）。"
     assumptions := ["仅提取五千万元定额上限用于与条例第五十五至五十七条单位罚款上限作数值对照。"]
     scopeNote := "不建模上一年度营业额百分之五比例上限，也不建模对直接负责的主管人员和其他直接责任人员的罚款及任职禁止。"
     externalFacts := ["是否构成情节严重及上一年度营业额基数。"] },
   pipl66SeriousCap⟩

/-! ## 处罚归属与有效条款边界 -/

/-- 第五十五至五十七条列举的条款互不重叠，且均属于条例有效（条号，款号）坐标。 -/
theorem targets_disjoint_and_valid :
    (art55Targets.all fun c => !(art56Targets.contains c || art57Targets.contains c)) = true ∧
    (art56Targets.all fun c => !art57Targets.contains c) = true ∧
    (art55Targets.all validClause) = true ∧
    (art56Targets.all validClause) = true ∧
    (art57Targets.all validClause) = true := by decide

/-- 无效（条号，款号）坐标一律 fail-closed 返回 `none`。 -/
theorem invalid_clause_fail_closed (c : Clause) (h : validClause c = false) :
    liabilityRule.expected c = none := by
  simp [liabilityRule, h]

/-- 典型无效坐标（如 `(0, 0)`、`(999, 99)`、第五十五条超款号 `(55, 2)`、第四十条超款号 `(40, 5)`）均返回 `none`。 -/
example :
    liabilityRule.expected (0, 0) = none ∧
    liabilityRule.expected (999, 99) = none ∧
    liabilityRule.expected (55, 2) = none ∧
    liabilityRule.expected (40, 5) = none := by decide

/-- 第四十条仅第一、二款归入第五十五条；第三、四款不在第五十五至五十七条列举中
（其中第三款为民事责任衔接、第四款为鼓励投保的倡导性条款，均非第五十八条转致处罚）。 -/
theorem art40_paragraph_split :
    liabilityRule.expected (40, 1) = some .art55 ∧
    liabilityRule.expected (40, 2) = some .art55 ∧
    liabilityRule.expected (40, 3) = some .notListedIn55to57 ∧
    liabilityRule.expected (40, 4) = some .notListedIn55to57 ∧
    liabilityRule.expected (40, 5) = none := by decide

/-- 第二十九条仅第二款归入第五十七条；第一、三款不在第五十五至五十七条列举中
（第一款为协调机制及部门行政职责，第三款为鼓励使用数据标签标识的倡导性条款，不适用第五十八条处罚）。 -/
theorem art29_paragraph_split :
    liabilityRule.expected (29, 1) = some .notListedIn55to57 ∧
    liabilityRule.expected (29, 2) = some .art57 ∧
    liabilityRule.expected (29, 3) = some .notListedIn55to57 ∧
    liabilityRule.expected (29, 4) = none := by decide

/-- 第三十条仅第二、三款归入第五十七条；第一款不在列举中（属网络数据处理者义务规范，违反时依第五十八条转致上位法）。 -/
theorem art30_paragraph_split :
    liabilityRule.expected (30, 1) = some .notListedIn55to57 ∧
    liabilityRule.expected (30, 2) = some .art57 ∧
    liabilityRule.expected (30, 3) = some .art57 ∧
    liabilityRule.expected (30, 4) = none := by decide

/-- 第五章第三十四至三十九条均为有效单款条文且都不在第五十五至五十七条直接列举中；
其中第三十五条、第三十七至三十九条设定义务或禁止性规范，违反时依第五十八条转致上位法；
第三十四条系主管部门协调机制职责（国家机关不履职依第六十条处理），第三十六条系国际条约衔接条款。 -/
theorem cross_border_not_listed_in_55to57 (c : Clause) (h : c ∈ crossBorderChapter) :
    liabilityRule.expected c = some .notListedIn55to57 := by
  simp [crossBorderChapter] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- 法律责任一章自身（第五十五至六十一条）均为有效单款条文且不在第五十五至五十七条列举的被处罚对象中
（超出第 1 款则 fail-closed 返回 `none`）。 -/
theorem liability_chapter_not_targeted (a : Nat) (h : a ∈ [55, 56, 57, 58, 59, 60, 61]) :
    liabilityRule.expected (a, 1) = some .notListedIn55to57 ∧
    liabilityRule.expected (a, 2) = none := by
  simp at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ## 单位罚款分档（单位：分）与临界边界 -/

/-- 第五十五条第一档对单位不设罚款（任意金额均返回 `false`）。 -/
theorem art55_base_no_fine (x : Nat) : art55FineRule.expected false x = false := by
  simp [art55FineRule, inBand, art55Base]

/-- 第五十五条第二档属于“处 100 万元以下罚款”的强制性罚款，`0` 分不满足该罚款档位。 -/
theorem art55_aggravated_zero_false : art55FineRule.expected true 0 = false := by
  decide

/-- 第五十五条第二档完整边界（`0` 拒绝、`1` 合法、`hi` 合法、`hi + 1` 拒绝），直接关联 `art55Aggravated` 与 `art55FineRule`。 -/
theorem art55_aggravated_boundaries :
    ∃ hi, art55Aggravated.lo = none ∧ art55Aggravated.hi = some hi ∧ 0 < hi ∧
      art55FineRule.expected true 0 = false ∧
      art55FineRule.expected true 1 = true ∧
      art55FineRule.expected true hi = true ∧
      art55FineRule.expected true (hi + 1) = false := by
  refine ⟨100_000_000, rfl, rfl, by decide, ?_, ?_, ?_, ?_⟩ <;> decide

/-- 第五十六条第一档完整边界（`0`、`lo - 1`、`lo`、`hi`、`hi + 1`），直接关联 `art56Base` 与 `art56FineRule`。 -/
theorem art56_base_boundaries :
    ∃ lo hi, art56Base.lo = some lo ∧ art56Base.hi = some hi ∧ 0 < lo ∧
      art56FineRule.expected false 0 = false ∧
      art56FineRule.expected false (lo - 1) = false ∧
      art56FineRule.expected false lo = true ∧
      art56FineRule.expected false hi = true ∧
      art56FineRule.expected false (hi + 1) = false := by
  refine ⟨10_000_000, 100_000_000, rfl, rfl, by decide, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- 第五十六条第二档完整边界（`0`、`lo - 1`、`lo`、`hi`、`hi + 1`），直接关联 `art56Aggravated` 与 `art56FineRule`。 -/
theorem art56_aggravated_boundaries :
    ∃ lo hi, art56Aggravated.lo = some lo ∧ art56Aggravated.hi = some hi ∧ 0 < lo ∧
      art56FineRule.expected true 0 = false ∧
      art56FineRule.expected true (lo - 1) = false ∧
      art56FineRule.expected true lo = true ∧
      art56FineRule.expected true hi = true ∧
      art56FineRule.expected true (hi + 1) = false := by
  refine ⟨100_000_000, 1_000_000_000, rfl, rfl, by decide, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- 第五十七条第一档完整边界（`0`、`lo - 1`、`lo`、`hi`、`hi + 1`），直接关联 `art57Base` 与 `art57FineRule`。 -/
theorem art57_base_boundaries :
    ∃ lo hi, art57Base.lo = some lo ∧ art57Base.hi = some hi ∧ 0 < lo ∧
      art57FineRule.expected false 0 = false ∧
      art57FineRule.expected false (lo - 1) = false ∧
      art57FineRule.expected false lo = true ∧
      art57FineRule.expected false hi = true ∧
      art57FineRule.expected false (hi + 1) = false := by
  refine ⟨5_000_000, 50_000_000, rfl, rfl, by decide, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- 第五十七条第二档完整边界（`0`、`lo - 1`、`lo`、`hi`、`hi + 1`），直接关联 `art57Aggravated` 与 `art57FineRule`。 -/
theorem art57_aggravated_boundaries :
    ∃ lo hi, art57Aggravated.lo = some lo ∧ art57Aggravated.hi = some hi ∧ 0 < lo ∧
      art57FineRule.expected true 0 = false ∧
      art57FineRule.expected true (lo - 1) = false ∧
      art57FineRule.expected true lo = true ∧
      art57FineRule.expected true hi = true ∧
      art57FineRule.expected true (hi + 1) = false := by
  refine ⟨50_000_000, 200_000_000, rfl, rfl, by decide, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- 第五十六条两档在 100 万元（100,000,000 分）处相接：第一档上限等于第二档下限且均落入两档。 -/
theorem art56_bands_meet :
    ∃ m, art56Base.hi = some m ∧ art56Aggravated.lo = some m ∧
      art56FineRule.expected false m = true ∧ art56FineRule.expected true m = true := by
  refine ⟨100_000_000, rfl, rfl, by decide, by decide⟩

/-- 第五十七条两档在 50 万元（50,000,000 分）处相接：第一档上限等于第二档下限且均落入两档。 -/
theorem art57_bands_meet :
    ∃ m, art57Base.hi = some m ∧ art57Aggravated.lo = some m ∧
      art57FineRule.expected false m = true ∧ art57FineRule.expected true m = true := by
  refine ⟨50_000_000, rfl, rfl, by decide, by decide⟩

/-- 第五十六条：第一档可罚金额均不超过第二档可罚金额。 -/
theorem art56_aggravated_not_below_base (x y : Nat)
    (hx : art56FineRule.expected false x = true)
    (hy : art56FineRule.expected true y = true) : x ≤ y := by
  simp [art56FineRule, inBand, art56Base, art56Aggravated] at hx hy
  omega

/-- 第五十七条：第一档可罚金额均不超过第二档可罚金额。 -/
theorem art57_aggravated_not_below_base (x y : Nat)
    (hx : art57FineRule.expected false x = true)
    (hy : art57FineRule.expected true y = true) : x ≤ y := by
  simp [art57FineRule, inBand, art57Base, art57Aggravated] at hx hy
  omega

/-- 第五十七条第一档可精确表示非整万元罚款（如 5.5 万元 = 5,500,000 分）。 -/
example : art57FineRule.expected false 5_500_000 = true := by decide

/-- 第五十五条第二档上限严格低于第五十七条第二档上限，且第五十七条第二档上限严格低于第五十六条第二档上限
（直接关联各条 `FineBand` 上界与 `FineRule.expected` 判定）。 -/
theorem art55_cap_lowest :
    ∃ c55 c57 c56,
      art55Aggravated.hi = some c55 ∧
      art57Aggravated.hi = some c57 ∧
      art56Aggravated.hi = some c56 ∧
      art55FineRule.expected true c55 = true ∧ art55FineRule.expected true (c55 + 1) = false ∧
      art57FineRule.expected true c57 = true ∧ art57FineRule.expected true (c57 + 1) = false ∧
      art56FineRule.expected true c56 = true ∧ art56FineRule.expected true (c56 + 1) = false ∧
      c55 < c57 ∧ c57 < c56 ∧ c55 < c56 := by
  refine ⟨100_000_000, 200_000_000, 1_000_000_000, rfl, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide⟩ <;> decide

/-! ## 与个保法第六十六条第二款的对照 -/

/-- 条例第五十五至五十七条第二档任何可罚单位金额及其法定上界，均严格低于 `pipl66SeriousRule`
所绑定的个保法第六十六条第二款 5,000 万元（5,000,000,000 分）单位定额罚款上限；
但条例第五十八条把部分其他义务/禁止性条款转致个保法等法律，二者是否会同时适用于同一行为，留待法学复核。 -/
theorem regulation_caps_below_pipl_serious :
    (∀ x, art55FineRule.expected true x = true → x < pipl66SeriousRule.expected) ∧
    (∀ x, art56FineRule.expected true x = true → x < pipl66SeriousRule.expected) ∧
    (∀ x, art57FineRule.expected true x = true → x < pipl66SeriousRule.expected) ∧
    (∃ c55 c56 c57,
      art55Aggravated.hi = some c55 ∧
      art56Aggravated.hi = some c56 ∧
      art57Aggravated.hi = some c57 ∧
      c55 < pipl66SeriousRule.expected ∧
      c56 < pipl66SeriousRule.expected ∧
      c57 < pipl66SeriousRule.expected) := by
  refine ⟨?_, ?_, ?_, ⟨100_000_000, 1_000_000_000, 200_000_000, rfl, rfl, rfl, by decide, by decide, by decide⟩⟩
  · intro x hx
    simp [art55FineRule, inBand, art55Aggravated, pipl66SeriousRule, pipl66SeriousCap] at hx ⊢
    omega
  · intro x hx
    simp [art56FineRule, inBand, art56Aggravated, pipl66SeriousRule, pipl66SeriousCap] at hx ⊢
    omega
  · intro x hx
    simp [art57FineRule, inBand, art57Aggravated, pipl66SeriousRule, pipl66SeriousCap] at hx ⊢
    omega

end CnLaw.Semantics.DataExport.Liability
