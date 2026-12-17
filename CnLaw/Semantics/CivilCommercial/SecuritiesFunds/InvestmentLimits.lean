import CnLaw.Kernel.LegalModel.Attributes

/-!
# 公募基金投资比例限制：双十、持有其他基金、杠杆上限与流动性下限

《公开募集证券投资基金运作管理办法》（证监会令第 104 号，2014 年 7 月 7 日公布，
2014 年 8 月 8 日施行）第 28 条、第 32 条第 1 款第（一）（二）（四）（五）（六）项
及第 2 款、第 4 款。
官方来源：中国证监会规章库 https://www.csrc.gov.cn/csrc/c106256/c1653978/content.shtml

金额、市值统一以人民币分计，持有数量以同一最小单位计。比例用交叉相乘比较，
不用浮点。“超过”不含本数，恰等于比例上限的，不属于禁止情形。
所有比例函数对零分母及不可能会计/持仓输入（如 `nav = 0`、`securityTotal = 0`、
`managerHeld > securityTotal`、`netAssets = 0`、`totalAssets < netAssets`）一律
fail-closed 返回 `none`。
被动超限后的调整期限（第 35 条）、建仓期（第 34 条）和关联交易（第 33 条）
不在本模块范围内。
-/
namespace CnLaw.Semantics.SecuritiesFunds.InvestmentLimits

open CnLaw

/-! ## 法源 -/

@[legal_source] def measuresArt28 : LawSource.SourceText where
  provision := ⟨.pending "public_fund_operation_measures" "公开募集证券投资基金运作管理办法",
    "2014-08-08", ArticleId.ordinary 28, "1"⟩
  quotation := "开放式基金应当保持不低于基金资产净值百分之五的现金或者到期日在一年以内的政府债券，以备支付基金份额持有人的赎回款项，但中国证监会规定的特殊基金品种除外。"

@[legal_source] def measuresArt32p1 : LawSource.SourceText where
  provision := ⟨.pending "public_fund_operation_measures" "公开募集证券投资基金运作管理办法",
    "2014-08-08", ArticleId.ordinary 32, "1"⟩
  quotation := "基金管理人运用基金财产进行证券投资，不得有下列情形：（一）一只基金持有一家公司发行的证券，其市值超过基金资产净值的百分之十；（二）同一基金管理人管理的全部基金持有一家公司发行的证券，超过该证券的百分之十；（三）基金财产参与股票发行申购，单只基金所申报的金额超过该基金的总资产，单只基金所申报的股票数量超过拟发行股票公司本次发行股票的总量；（四）一只基金持有其他基金（不含货币市场基金），其市值超过基金资产净值的百分之十，但基金中基金除外；（五）基金中基金持有其他单只基金，其市值超过基金资产净值的百分之二十，或者投资于其他基金中基金；（六）基金总资产超过基金净资产的百分之一百四十；（七）违反基金合同关于投资范围、投资策略和投资比例等约定；（八）中国证监会规定禁止的其他情形。"

@[legal_source] def measuresArt32p2 : LawSource.SourceText where
  provision := ⟨.pending "public_fund_operation_measures" "公开募集证券投资基金运作管理办法",
    "2014-08-08", ArticleId.ordinary 32, "2"⟩
  quotation := "完全按照有关指数的构成比例进行证券投资的基金品种可以不受前款第（一）项、第（二）项规定的比例限制。"

@[legal_source] def measuresArt32p4 : LawSource.SourceText where
  provision := ⟨.pending "public_fund_operation_measures" "公开募集证券投资基金运作管理办法",
    "2014-08-08", ArticleId.ordinary 32, "4"⟩
  quotation := "中国证监会另行规定的其它特殊基金品种可不受上述比例的限制。"

/-! ## 双十比例限制（第 32 条第 1 款第（一）（二）项及第 2、4 款） -/

/-- 一只基金持有一家公司发行的证券的一组数据。 -/
@[legal_model] structure IssuerHolding where
  /-- 持有市值（分） -/
  marketValue : Nat
  /-- 基金资产净值（分） -/
  nav : Nat
  /-- 本基金管理人管理的全部基金合计持有该证券的数量 -/
  managerHeld : Nat
  /-- 该证券的总量 -/
  securityTotal : Nat
  deriving DecidableEq

/-- 第 32 条第 1 款第（一）项：持有市值超过基金资产净值的百分之十；
`nav = 0` 时 fail-closed 返回 `none`。 -/
@[legal_model] def overTenPctOfNav (h : IssuerHolding) : Option Bool :=
  if h.nav = 0 then none
  else some (decide (h.nav * 10 < h.marketValue * 100))

/-- 第 32 条第 1 款第（二）项：同一管理人全部基金持有量超过该证券的百分之十；
`securityTotal = 0` 或 `managerHeld > securityTotal` 时 fail-closed 返回 `none`。 -/
@[legal_model] def overTenPctOfSecurity (h : IssuerHolding) : Option Bool :=
  if h.securityTotal = 0 || h.securityTotal < h.managerHeld then none
  else some (decide (h.securityTotal * 10 < h.managerHeld * 100))

/-- 第 32 条第 1、2、4 款涉及的基金品种法定分类，不表示行动。 -/
@[legal_model, legal_non_action] inductive FundKind where
  /-- 一只基金（一般基金品种） -/
  | ordinary
  /-- 完全按照有关指数的构成比例进行证券投资的基金品种 -/
  | fullIndexReplication
  /-- 中国证监会另行规定的其它特殊基金品种 -/
  | specialOther
  deriving DecidableEq

@[legal_model] def fundKinds : LegalModel (List FundKind) :=
  ⟨{ source := measuresArt32p1
     methods := [.literal, .systematic]
     supporting :=
       [ ⟨measuresArt32p2, .relatedProvision, "第 2 款规定完全按照有关指数的构成比例进行证券投资的基金品种。"⟩
       , ⟨measuresArt32p4, .relatedProvision, "第 4 款规定中国证监会另行规定的其它特殊基金品种。"⟩ ]
     conclusion := "基金品种按一般基金、完全复制指数品种与证监会另行规定的其它特殊基金品种三分。"
     scopeNote := "仅对应第 32 条第 1、2、4 款的适用主体分类。" },
   [.ordinary, .fullIndexReplication, .specialOther]⟩

@[legal_model] def fundKindMapping : LegalModel.EnumerationMapping fundKinds where
  entries :=
    [ ("一只基金", [.ordinary])
    , ("完全按照有关指数的构成比例进行证券投资的基金品种", [.fullIndexReplication])
    , ("中国证监会另行规定的其它特殊基金品种", [.specialOther]) ]

/-- 适用第（一）（二）项的品种：完全按照指数构成比例投资的品种除外；
其他特殊品种是否除外留待复核，单独输出。 -/
@[legal_auxiliary "对双十比例与豁免核验结果的技术状态分类，不是法条明文列举类型。"]
inductive LimitStatus where
  | withinLimit
  | exceedsLimit
  | exemptIndex
  | reviewSpecial
  deriving DecidableEq

@[legal_model] def doubleTenStatus (k : FundKind) (h : IssuerHolding) : Option LimitStatus :=
  if h.nav = 0 || h.securityTotal = 0 || h.securityTotal < h.managerHeld then none
  else match k with
    | .fullIndexReplication => some .exemptIndex
    | .specialOther => some .reviewSpecial
    | .ordinary =>
      if h.nav * 10 < h.marketValue * 100 || h.securityTotal * 10 < h.managerHeld * 100 then
        some .exceedsLimit
      else
        some .withinLimit

@[legal_model] def doubleTenBinding :
    LegalModel ((IssuerHolding → Option Bool) × (IssuerHolding → Option Bool) ×
      (FundKind → IssuerHolding → Option LimitStatus)) :=
  LegalModel.mk
    { source := measuresArt32p1
      methods := [.literal, .systematic]
      supporting :=
        [ ⟨measuresArt32p2, .relatedProvision, "第 2 款规定完全按照有关指数构成比例进行证券投资的基金品种可以不受前款第（一）（二）项比例限制。"⟩
        , ⟨measuresArt32p4, .relatedProvision, "第 4 款规定中国证监会另行规定的其它特殊基金品种可不受上述比例限制，是否豁免留待按具体规定复核。"⟩ ]
      conclusion := "一般基金持有一家公司发行的证券市值超过基金资产净值 10%，或同一管理人全部基金持有量超过该证券总量 10% 的，构成超限；恰等于 10% 不构成“超过”。完全复制指数品种豁免双十限制；证监会另行规定的其他特殊品种单列待复核；零分母或持仓超总量等非法输入一律 fail-closed 返回 none。"
      scopeNote := "仅核验单时点双十比例与指数/特殊品种豁免分流；不处理第 34 条建仓期、第 35 条被动超限调整期或合同更严约定。"
      assumptions := ["“超过”按严格大于解释；金额以整数分计、数量以同一最小单位计，通过交叉相乘比较。"]
      externalFacts := ["证券市值、基金资产净值、同一管理人合并持仓量、该证券总量、基金品种分类及证监会特殊品种规定。"] }
    (overTenPctOfNav, overTenPctOfSecurity, doubleTenStatus)

theorem overTenPctOfNav_none_iff (h : IssuerHolding) :
    overTenPctOfNav h = none ↔ h.nav = 0 := by
  by_cases hn : h.nav = 0 <;> simp [overTenPctOfNav, hn]

theorem overTenPctOfNav_iff (h : IssuerHolding) :
    overTenPctOfNav h = some true ↔ 0 < h.nav ∧ h.nav * 10 < h.marketValue * 100 := by
  by_cases hn : h.nav = 0 <;> simp [overTenPctOfNav, hn] <;> omega

theorem overTenPctOfNav_false_iff (h : IssuerHolding) :
    overTenPctOfNav h = some false ↔ 0 < h.nav ∧ h.marketValue * 100 ≤ h.nav * 10 := by
  by_cases hn : h.nav = 0 <;> simp [overTenPctOfNav, hn] <;> omega

theorem overTenPctOfSecurity_none_iff (h : IssuerHolding) :
    overTenPctOfSecurity h = none ↔ h.securityTotal = 0 ∨ h.securityTotal < h.managerHeld := by
  by_cases hs : h.securityTotal = 0 <;> by_cases hm : h.securityTotal < h.managerHeld <;>
    simp [overTenPctOfSecurity, hs, hm]

theorem overTenPctOfSecurity_iff (h : IssuerHolding) :
    overTenPctOfSecurity h = some true ↔
      0 < h.securityTotal ∧ h.managerHeld ≤ h.securityTotal ∧
      h.securityTotal * 10 < h.managerHeld * 100 := by
  by_cases hs : h.securityTotal = 0 <;> by_cases hm : h.securityTotal < h.managerHeld <;>
    simp [overTenPctOfSecurity, hs, hm] <;> omega

theorem overTenPctOfSecurity_false_iff (h : IssuerHolding) :
    overTenPctOfSecurity h = some false ↔
      0 < h.securityTotal ∧ h.managerHeld ≤ h.securityTotal ∧
      h.managerHeld * 100 ≤ h.securityTotal * 10 := by
  by_cases hs : h.securityTotal = 0 <;> by_cases hm : h.securityTotal < h.managerHeld <;>
    simp [overTenPctOfSecurity, hs, hm] <;> omega

/-- 恰等于百分之十不构成“超过”（需满足正分母前提）。 -/
theorem equal_ten_pct_nav_ok (n : Nat) (hn : 0 < n) :
    overTenPctOfNav ⟨n * 10, n * 100, 0, 1⟩ = some false := by
  rw [overTenPctOfNav_false_iff]; dsimp; omega

theorem equal_ten_pct_security_ok (n : Nat) (hn : 0 < n) :
    overTenPctOfSecurity ⟨0, 1, n * 10, n * 100⟩ = some false := by
  rw [overTenPctOfSecurity_false_iff]; dsimp; omega

/-- 在恰等于百分之十的基础上多持有一个最小单位，即构成超过。 -/
theorem one_unit_over_nav (n : Nat) (hn : 0 < n) :
    overTenPctOfNav ⟨n * 10 + 1, n * 100, 0, 1⟩ = some true := by
  rw [overTenPctOfNav_iff]; dsimp; omega

theorem one_unit_over_security (n : Nat) (hn : 0 < n) :
    overTenPctOfSecurity ⟨0, 1, n * 10 + 1, n * 100⟩ = some true := by
  rw [overTenPctOfSecurity_iff]; dsimp; omega

/-- 持有市值或持有量增加（仍在合法区间内），不会使原本超过上限的持仓回到上限以内。 -/
theorem overTenPctOfNav_mono {h : IssuerHolding} {v : Nat} (hv : h.marketValue ≤ v)
    (ho : overTenPctOfNav h = some true) : overTenPctOfNav { h with marketValue := v } = some true := by
  rw [overTenPctOfNav_iff] at ho ⊢; dsimp; omega

theorem overTenPctOfSecurity_mono {h : IssuerHolding} {q : Nat} (hq : h.managerHeld ≤ q)
    (hqtot : q ≤ h.securityTotal) (ho : overTenPctOfSecurity h = some true) :
    overTenPctOfSecurity { h with managerHeld := q } = some true := by
  rw [overTenPctOfSecurity_iff] at ho ⊢; dsimp; omega

/-- 第（二）项按管理人合并计算：两只各自未超过 10% 的基金合计持仓仍不超过证券总量时，可超过 10%。 -/
theorem aggregate_can_exceed (singleFund otherFunds total : Nat)
    (ht : 0 < total) (hle : singleFund + otherFunds ≤ total)
    (h1 : singleFund * 100 ≤ total * 10)
    (h2 : otherFunds * 100 ≤ total * 10)
    (hsum : total * 10 < (singleFund + otherFunds) * 100) :
    overTenPctOfSecurity ⟨0, 1, singleFund, total⟩ = some false ∧
    overTenPctOfSecurity ⟨0, 1, otherFunds, total⟩ = some false ∧
    overTenPctOfSecurity ⟨0, 1, singleFund + otherFunds, total⟩ = some true := by
  refine ⟨?_, ?_, ?_⟩
  · rw [overTenPctOfSecurity_false_iff]; dsimp; omega
  · rw [overTenPctOfSecurity_false_iff]; dsimp; omega
  · rw [overTenPctOfSecurity_iff]; dsimp; omega

/-- 具体见证：两只各持有证券总量 6% 的基金（均未超限），合并持有 12%（超过 10%）。 -/
theorem aggregate_can_exceed_witness :
    overTenPctOfSecurity ⟨0, 1, 60, 1000⟩ = some false ∧
    overTenPctOfSecurity ⟨0, 1, 60 + 60, 1000⟩ = some true := by
  decide

theorem doubleTenStatus_none_iff (k : FundKind) (h : IssuerHolding) :
    doubleTenStatus k h = none ↔ h.nav = 0 ∨ h.securityTotal = 0 ∨ h.securityTotal < h.managerHeld := by
  unfold doubleTenStatus
  by_cases h1 : h.nav = 0 <;> by_cases h2 : h.securityTotal = 0 <;>
    by_cases h3 : h.securityTotal < h.managerHeld <;> simp [h1, h2, h3]
  cases k <;> simp
  split <;> simp

theorem index_exempt (h : IssuerHolding) (hnav : 0 < h.nav) (hsec : 0 < h.securityTotal)
    (hle : h.managerHeld ≤ h.securityTotal) :
    doubleTenStatus .fullIndexReplication h = some .exemptIndex := by
  unfold doubleTenStatus
  have h1 : h.nav ≠ 0 := by omega
  have h2 : h.securityTotal ≠ 0 := by omega
  have h3 : ¬ h.securityTotal < h.managerHeld := by omega
  simp [h1, h2, h3]

theorem special_review (h : IssuerHolding) (hnav : 0 < h.nav) (hsec : 0 < h.securityTotal)
    (hle : h.managerHeld ≤ h.securityTotal) :
    doubleTenStatus .specialOther h = some .reviewSpecial := by
  unfold doubleTenStatus
  have h1 : h.nav ≠ 0 := by omega
  have h2 : h.securityTotal ≠ 0 := by omega
  have h3 : ¬ h.securityTotal < h.managerHeld := by omega
  simp [h1, h2, h3]

theorem ordinary_exceeds_iff (h : IssuerHolding) :
    doubleTenStatus .ordinary h = some .exceedsLimit ↔
      0 < h.nav ∧ 0 < h.securityTotal ∧ h.managerHeld ≤ h.securityTotal ∧
      (h.nav * 10 < h.marketValue * 100 ∨ h.securityTotal * 10 < h.managerHeld * 100) := by
  unfold doubleTenStatus
  by_cases h1 : h.nav = 0 <;> by_cases h2 : h.securityTotal = 0 <;>
    by_cases h3 : h.securityTotal < h.managerHeld <;> simp [h1, h2, h3]
  · omega
  · by_cases ha : h.nav * 10 < h.marketValue * 100 <;>
      by_cases hb : h.securityTotal * 10 < h.managerHeld * 100 <;> simp [ha, hb] <;> omega

theorem ordinary_within_iff (h : IssuerHolding) :
    doubleTenStatus .ordinary h = some .withinLimit ↔
      0 < h.nav ∧ 0 < h.securityTotal ∧ h.managerHeld ≤ h.securityTotal ∧
      h.marketValue * 100 ≤ h.nav * 10 ∧ h.managerHeld * 100 ≤ h.securityTotal * 10 := by
  unfold doubleTenStatus
  by_cases h1 : h.nav = 0
  · simp [h1]
  · by_cases h2 : h.securityTotal = 0
    · simp [h1, h2]
    · by_cases h3 : h.securityTotal < h.managerHeld
      · simp [h1, h2, h3]; omega
      · by_cases ha : h.nav * 10 < h.marketValue * 100 <;>
          by_cases hb : h.securityTotal * 10 < h.managerHeld * 100 <;>
          simp [h1, h2, h3, ha, hb] <;> omega

theorem ordinary_decided (h : IssuerHolding) (hnav : 0 < h.nav) (hsec : 0 < h.securityTotal)
    (hle : h.managerHeld ≤ h.securityTotal) :
    doubleTenStatus .ordinary h = some .withinLimit ∨ doubleTenStatus .ordinary h = some .exceedsLimit := by
  have h1 : h.nav ≠ 0 := by omega
  have h2 : h.securityTotal ≠ 0 := by omega
  have h3 : ¬ h.securityTotal < h.managerHeld := by omega
  by_cases ha : h.nav * 10 < h.marketValue * 100 <;>
    by_cases hb : h.securityTotal * 10 < h.managerHeld * 100 <;>
    simp [doubleTenStatus, h1, h2, h3, ha, hb]

/-! ## 持有其他基金限制与基金中基金规则（第 32 条第 1 款第（四）（五）项及第 4 款） -/

/-- 基金持有其他基金份额的数据。 -/
@[legal_model] structure FundHolding where
  /-- 持有的其他基金（不含货币市场基金）市值（分） -/
  otherFundsValue : Nat
  /-- 持有其他单只基金的市值（分），用于基金中基金 -/
  singleOtherFundValue : Nat
  /-- 本基金资产净值（分） -/
  nav : Nat
  /-- 是否投资于其他基金中基金 -/
  investsInFoF : Bool
  deriving DecidableEq

/-- 基金类别，区分基金中基金与其他一只基金，不表示行动。 -/
@[legal_model, legal_non_action] inductive FundCategory where
  /-- 基金中基金 -/
  | fundOfFunds
  /-- 一只基金（非基金中基金） -/
  | other
  deriving DecidableEq

@[legal_model] def fundCategories : LegalModel (List FundCategory) :=
  ⟨{ source := measuresArt32p1
     methods := [.literal]
     conclusion := "第 32 条第 1 款第（四）（五）项区分“基金中基金”与一般“一只基金”。"
     scopeNote := "仅对应第 32 条第 1 款第（四）（五）项的主体区分。" },
   [.fundOfFunds, .other]⟩

@[legal_model] def fundCategoryMapping : LegalModel.EnumerationMapping fundCategories where
  entries :=
    [ ("基金中基金", [.fundOfFunds])
    , ("一只基金", [.other]) ]

/-- 第 32 条第 1 款第（四）（五）（六）项通用检查状态。 -/
@[legal_auxiliary "对单项比例与特殊品种豁免核验结果的技术状态分类，不是法条明文列举类型。"]
inductive ItemCheckStatus where
  | withinLimit
  | exceedsLimit
  | notApplicable
  | reviewSpecial
  deriving DecidableEq

/-- 第 32 条第 1 款第（四）项及第 4 款：一只基金持有其他基金（不含货币市场基金）
市值超过基金资产净值的百分之十，基金中基金除外；属于证监会另行规定的其它特殊
基金品种的，留待按特殊规定复核；`nav = 0` 时 fail-closed 返回 `none`。 -/
@[legal_model] def item4Status (k : FundKind) (c : FundCategory) (f : FundHolding) :
    Option ItemCheckStatus :=
  if f.nav = 0 then none
  else match c with
    | .fundOfFunds => some .notApplicable
    | .other => match k with
      | .specialOther => some .reviewSpecial
      | .ordinary | .fullIndexReplication =>
        if f.nav * 10 < f.otherFundsValue * 100 then some .exceedsLimit else some .withinLimit

/-- 第 32 条第 1 款第（五）项及第 4 款：基金中基金持有其他单只基金市值超过
基金资产净值的百分之二十，或者投资于其他基金中基金；第 4 款仅豁免“上述比例”
而不豁免禁止投资其他基金中基金；`nav = 0` 时 fail-closed 返回 `none`。 -/
@[legal_model] def item5Status (k : FundKind) (c : FundCategory) (f : FundHolding) :
    Option ItemCheckStatus :=
  if f.nav = 0 then none
  else match c with
    | .other => some .notApplicable
    | .fundOfFunds =>
      if f.investsInFoF then some .exceedsLimit
      else match k with
        | .specialOther => some .reviewSpecial
        | .ordinary | .fullIndexReplication =>
          if f.nav * 20 < f.singleOtherFundValue * 100 then some .exceedsLimit else some .withinLimit

@[legal_model] def fundHoldingBinding :
    LegalModel ((FundKind → FundCategory → FundHolding → Option ItemCheckStatus) ×
      (FundKind → FundCategory → FundHolding → Option ItemCheckStatus)) :=
  LegalModel.mk
    { source := measuresArt32p1
      methods := [.literal, .systematic]
      supporting :=
        [ ⟨measuresArt32p4, .relatedProvision, "第 4 款规定中国证监会另行规定的其它特殊基金品种可不受上述比例的限制。"⟩ ]
      conclusion := "非基金中基金持有其他基金（不含货币市场基金）市值超过基金资产净值 10% 的，触发第（四）项禁止；基金中基金持有其他单只基金市值超过基金资产净值 20% 或投资于其他基金中基金的，触发第（五）项禁止；两项适用主体互斥；属于第 4 款其它特殊基金品种的，比例部分单列待复核；nav = 0 时 fail-closed 返回 none。"
      scopeNote := "仅核验第（四）（五）项比例、禁止套嵌与第 4 款特殊品种分流；货币市场基金剔除及被动超限调整期由外部另行核定。"
      assumptions := ["“超过”不含本数；输入 otherFundsValue 已剔除货币市场基金；第 4 款“上述比例”豁免不延及禁止投资其他基金中基金。"]
      externalFacts := ["基金品种分类、基金是否属于基金中基金、持有其他基金及单只基金市值、基金资产净值、是否投资于其他基金中基金。"] }
    (item4Status, item5Status)

theorem item4Status_none_iff (k : FundKind) (c : FundCategory) (f : FundHolding) :
    item4Status k c f = none ↔ f.nav = 0 := by
  unfold item4Status
  by_cases hn : f.nav = 0 <;> simp [hn]
  cases c <;> cases k <;> simp
  all_goals (split <;> simp)

theorem item5Status_none_iff (k : FundKind) (c : FundCategory) (f : FundHolding) :
    item5Status k c f = none ↔ f.nav = 0 := by
  unfold item5Status
  by_cases hn : f.nav = 0 <;> simp [hn]
  cases c <;> simp
  by_cases hf : f.investsInFoF = true <;> simp [hf]
  cases k <;> simp
  all_goals (split <;> simp)

theorem item4_item5_disjoint_scope (k : FundKind) (c : FundCategory) (f : FundHolding) (hn : 0 < f.nav) :
    (c = .fundOfFunds → item4Status k c f = some .notApplicable) ∧
    (c = .other → item5Status k c f = some .notApplicable) := by
  have hnz : f.nav ≠ 0 := by omega
  cases c <;> simp [item4Status, item5Status, hnz]

theorem item4_special_review (f : FundHolding) (hn : 0 < f.nav) :
    item4Status .specialOther .other f = some .reviewSpecial := by
  have hnz : f.nav ≠ 0 := by omega
  simp [item4Status, hnz]

theorem item4_exceeds_iff (k : FundKind) (f : FundHolding) (hk : k ≠ .specialOther) :
    item4Status k .other f = some .exceedsLimit ↔
      0 < f.nav ∧ f.nav * 10 < f.otherFundsValue * 100 := by
  by_cases hn : f.nav = 0
  · simp [item4Status, hn]
  · cases k
    · by_cases hlt : f.nav * 10 < f.otherFundsValue * 100 <;> simp [item4Status, hn, hlt] <;> omega
    · by_cases hlt : f.nav * 10 < f.otherFundsValue * 100 <;> simp [item4Status, hn, hlt] <;> omega
    · exact absurd rfl hk

theorem item4_within_iff (k : FundKind) (f : FundHolding) (hk : k ≠ .specialOther) :
    item4Status k .other f = some .withinLimit ↔
      0 < f.nav ∧ f.otherFundsValue * 100 ≤ f.nav * 10 := by
  by_cases hn : f.nav = 0
  · simp [item4Status, hn]
  · cases k
    · by_cases hlt : f.nav * 10 < f.otherFundsValue * 100 <;> simp [item4Status, hn, hlt] <;> omega
    · by_cases hlt : f.nav * 10 < f.otherFundsValue * 100 <;> simp [item4Status, hn, hlt] <;> omega
    · exact absurd rfl hk

theorem item4_ten_boundary (k : FundKind) (n : Nat) (hk : k ≠ .specialOther) (hn : 0 < n) :
    item4Status k .other ⟨n * 10, 0, n * 100, false⟩ = some .withinLimit ∧
    item4Status k .other ⟨n * 10 + 1, 0, n * 100, false⟩ = some .exceedsLimit := by
  refine ⟨?_, ?_⟩
  · rw [item4_within_iff k _ hk]; dsimp; omega
  · rw [item4_exceeds_iff k _ hk]; dsimp; omega

theorem item5_invests_in_fof (k : FundKind) (f : FundHolding) (hn : 0 < f.nav)
    (hf : f.investsInFoF = true) :
    item5Status k .fundOfFunds f = some .exceedsLimit := by
  have hnz : f.nav ≠ 0 := by omega
  simp [item5Status, hnz, hf]

theorem item5_special_review (f : FundHolding) (hn : 0 < f.nav) (hf : f.investsInFoF = false) :
    item5Status .specialOther .fundOfFunds f = some .reviewSpecial := by
  have hnz : f.nav ≠ 0 := by omega
  simp [item5Status, hnz, hf]

theorem item5_exceeds_iff (k : FundKind) (f : FundHolding) (hk : k ≠ .specialOther) :
    item5Status k .fundOfFunds f = some .exceedsLimit ↔
      0 < f.nav ∧ (f.investsInFoF = true ∨ f.nav * 20 < f.singleOtherFundValue * 100) := by
  by_cases hn : f.nav = 0
  · simp [item5Status, hn]
  · by_cases hf : f.investsInFoF = true
    · simp [item5Status, hn, hf]; omega
    · cases k
      · by_cases hlt : f.nav * 20 < f.singleOtherFundValue * 100 <;>
          simp [item5Status, hn, hf, hlt] <;> omega
      · by_cases hlt : f.nav * 20 < f.singleOtherFundValue * 100 <;>
          simp [item5Status, hn, hf, hlt] <;> omega
      · exact absurd rfl hk

theorem item5_within_iff (k : FundKind) (f : FundHolding) (hk : k ≠ .specialOther) :
    item5Status k .fundOfFunds f = some .withinLimit ↔
      0 < f.nav ∧ f.investsInFoF = false ∧ f.singleOtherFundValue * 100 ≤ f.nav * 20 := by
  by_cases hn : f.nav = 0
  · simp [item5Status, hn]
  · by_cases hf : f.investsInFoF = true
    · simp [item5Status, hn, hf]
    · cases k
      · by_cases hlt : f.nav * 20 < f.singleOtherFundValue * 100 <;>
          simp [item5Status, hn, hf, hlt] <;> omega
      · by_cases hlt : f.nav * 20 < f.singleOtherFundValue * 100 <;>
          simp [item5Status, hn, hf, hlt] <;> omega
      · exact absurd rfl hk

theorem fof_twenty_boundary (k : FundKind) (n : Nat) (hk : k ≠ .specialOther) (hn : 0 < n) :
    item5Status k .fundOfFunds ⟨0, n * 20, n * 100, false⟩ = some .withinLimit ∧
    item5Status k .fundOfFunds ⟨0, n * 20 + 1, n * 100, false⟩ = some .exceedsLimit := by
  refine ⟨?_, ?_⟩
  · rw [item5_within_iff k _ hk]; dsimp; exact ⟨by omega, rfl, by omega⟩
  · rw [item5_exceeds_iff k _ hk]; dsimp; exact ⟨by omega, Or.inr (by omega)⟩

/-! ## 杠杆上限（第 32 条第 1 款第（六）项及第 4 款）与流动性下限（第 28 条） -/

/-- 第 32 条第 1 款第（六）项及第 4 款：基金总资产超过基金净资产的百分之一百四十；
属于证监会另行规定的其它特殊基金品种的，留待按特殊规定复核；
`netAssets = 0` 或 `totalAssets < netAssets` 时 fail-closed 返回 `none`。 -/
@[legal_model] def leverageStatus (k : FundKind) (totalAssets netAssets : Nat) :
    Option ItemCheckStatus :=
  if netAssets = 0 || totalAssets < netAssets then none
  else match k with
    | .specialOther => some .reviewSpecial
    | .ordinary | .fullIndexReplication =>
      if netAssets * 140 < totalAssets * 100 then some .exceedsLimit else some .withinLimit

@[legal_model] def leverageBinding : LegalModel (FundKind → Nat → Nat → Option ItemCheckStatus) :=
  LegalModel.mk
    { source := measuresArt32p1
      methods := [.literal, .systematic]
      supporting :=
        [ ⟨measuresArt32p4, .relatedProvision, "第 4 款规定中国证监会另行规定的其它特殊基金品种可不受上述比例的限制。"⟩ ]
      conclusion := "基金总资产超过基金净资产 140% 的构成杠杆超限；恰等于 140% 不构成超限；属于第 4 款其它特殊基金品种的单列待复核；净资产为零或总资产小于净资产的非法输入 fail-closed 返回 none。"
      scopeNote := "仅核验第 32 条第 1 款第（六）项杠杆上限与第 4 款特殊品种分流，不处理第 35 条调整期。"
      assumptions := ["“超过”不含本数；总资产与净资产以相同整数分单位交叉相乘比较。"]
      externalFacts := ["基金品种分类、经核定的基金总资产与基金净资产金额。"] }
    leverageStatus

theorem leverage_none_iff (k : FundKind) (t n : Nat) :
    leverageStatus k t n = none ↔ n = 0 ∨ t < n := by
  unfold leverageStatus
  by_cases hn : n = 0 <;> by_cases ht : t < n <;> simp [hn, ht]
  cases k <;> simp
  all_goals (split <;> simp)

theorem leverage_special_review (t n : Nat) (hn : 0 < n) (hle : n ≤ t) :
    leverageStatus .specialOther t n = some .reviewSpecial := by
  unfold leverageStatus
  have h1 : n ≠ 0 := by omega
  have h2 : ¬ t < n := by omega
  simp [h1, h2]

theorem leverage_exceeds_iff (k : FundKind) (t n : Nat) (hk : k ≠ .specialOther) :
    leverageStatus k t n = some .exceedsLimit ↔ 0 < n ∧ n ≤ t ∧ n * 140 < t * 100 := by
  by_cases hn : n = 0 <;> by_cases ht : t < n
  · simp [leverageStatus, hn]
  · simp [leverageStatus, hn]
  · simp [leverageStatus, hn, ht]; omega
  · cases k
    · by_cases hlt : n * 140 < t * 100 <;> simp [leverageStatus, hn, ht, hlt] <;> omega
    · by_cases hlt : n * 140 < t * 100 <;> simp [leverageStatus, hn, ht, hlt] <;> omega
    · exact absurd rfl hk

theorem leverage_within_iff (k : FundKind) (t n : Nat) (hk : k ≠ .specialOther) :
    leverageStatus k t n = some .withinLimit ↔ 0 < n ∧ n ≤ t ∧ t * 100 ≤ n * 140 := by
  by_cases hn : n = 0 <;> by_cases ht : t < n
  · simp [leverageStatus, hn]
  · simp [leverageStatus, hn]
  · simp [leverageStatus, hn, ht]; omega
  · cases k
    · by_cases hlt : n * 140 < t * 100 <;> simp [leverageStatus, hn, ht, hlt] <;> omega
    · by_cases hlt : n * 140 < t * 100 <;> simp [leverageStatus, hn, ht, hlt] <;> omega
    · exact absurd rfl hk

theorem leverage_boundary (k : FundKind) (n : Nat) (hk : k ≠ .specialOther) (hn : 0 < n) :
    leverageStatus k (n * 140) (n * 100) = some .withinLimit ∧
    leverageStatus k (n * 140 + 1) (n * 100) = some .exceedsLimit := by
  refine ⟨?_, ?_⟩
  · rw [leverage_within_iff k _ _ hk]; omega
  · rw [leverage_exceeds_iff k _ _ hk]; omega

/-- 第 28 条流动性下限核验结果分类，不是法条明文列举类型。 -/
@[legal_auxiliary "对第 28 条流动性下限核验结果的技术状态分类，不是法条明文列举类型。"]
inductive LiquidityStatus where
  | compliant
  | shortfall
  | notOpenEnd
  | specialExempt
  deriving DecidableEq

/-- 第 28 条：开放式基金应当保持不低于基金资产净值百分之五的现金或者
到期日在一年以内的政府债券，但中国证监会规定的特殊基金品种除外。
非开放式基金返回 `notOpenEnd`，开放式中的特殊基金品种返回 `specialExempt`；
`nav = 0` 时 fail-closed 返回 `none`。 -/
@[legal_model] def liquidityStatus (isOpenEnd csrcSpecialVariety : Bool)
    (cashAndShortGov nav : Nat) : Option LiquidityStatus :=
  if nav = 0 then none
  else if !isOpenEnd then some .notOpenEnd
  else if csrcSpecialVariety then some .specialExempt
  else if cashAndShortGov * 100 < nav * 5 then some .shortfall
  else some .compliant

@[legal_model] def liquidityBinding : LegalModel (Bool → Bool → Nat → Nat → Option LiquidityStatus) :=
  LegalModel.mk
    { source := measuresArt28
      methods := [.literal]
      conclusion := "开放式基金（非证监会规定的特殊基金品种）持有的现金或者到期日在一年以内的政府债券低于基金资产净值 5% 的，构成流动性不足；恰等于 5% 满足“不低于”要求；非开放式基金不适用该条，开放式特殊基金品种豁免；nav = 0 时 fail-closed 返回 none。"
      scopeNote := "核验第 28 条开放式基金流动性下限及其适用主体与特殊品种除外但书。"
      assumptions := ["“不低于”含本数；金额以整数分计并通过交叉相乘比较。"]
      externalFacts := ["基金是否属于开放式基金、是否属于证监会规定的特殊品种、经核定的现金及一年内到期政府债券金额与基金资产净值。"] }
    liquidityStatus

theorem liquidity_none_iff (isOpenEnd special : Bool) (c n : Nat) :
    liquidityStatus isOpenEnd special c n = none ↔ n = 0 := by
  unfold liquidityStatus
  by_cases hn : n = 0 <;> simp [hn]
  cases isOpenEnd <;> cases special <;> simp
  split <;> simp

theorem liquidity_not_open_end (special : Bool) (c n : Nat) (hn : 0 < n) :
    liquidityStatus false special c n = some .notOpenEnd := by
  have hnz : n ≠ 0 := by omega
  simp [liquidityStatus, hnz]

theorem liquidity_special_exempt (c n : Nat) (hn : 0 < n) :
    liquidityStatus true true c n = some .specialExempt := by
  have hnz : n ≠ 0 := by omega
  simp [liquidityStatus, hnz]

theorem liquidity_shortfall_iff (c n : Nat) :
    liquidityStatus true false c n = some .shortfall ↔ 0 < n ∧ c * 100 < n * 5 := by
  by_cases hn : n = 0
  · simp [liquidityStatus, hn]
  · by_cases hlt : c * 100 < n * 5 <;> simp [liquidityStatus, hn, hlt] <;> omega

theorem liquidity_compliant_iff (c n : Nat) :
    liquidityStatus true false c n = some .compliant ↔ 0 < n ∧ n * 5 ≤ c * 100 := by
  by_cases hn : n = 0
  · simp [liquidityStatus, hn]
  · by_cases hlt : c * 100 < n * 5 <;> simp [liquidityStatus, hn, hlt] <;> omega

theorem liquidity_boundary (n : Nat) (hn : 0 < n) :
    liquidityStatus true false (n * 5) (n * 100) = some .compliant ∧
    liquidityStatus true false (n * 5 - 1) (n * 100) = some .shortfall := by
  refine ⟨?_, ?_⟩
  · rw [liquidity_compliant_iff]; omega
  · rw [liquidity_shortfall_iff]; omega

/-- 第（一）项以上限约束资产端，第 28 条以下限约束流动性资产，二者可以同时满足。 -/
theorem limits_jointly_satisfiable :
    overTenPctOfNav ⟨1000, 10000, 0, 1⟩ = some false ∧
    liquidityStatus true false 500 10000 = some .compliant := by
  decide

example : doubleTenStatus .ordinary ⟨1000, 10000, 100, 1000⟩ = some .withinLimit := by decide
example : doubleTenStatus .ordinary ⟨1001, 10000, 100, 1000⟩ = some .exceedsLimit := by decide
example : doubleTenStatus .ordinary ⟨500, 10000, 101, 1000⟩ = some .exceedsLimit := by decide
example : doubleTenStatus .fullIndexReplication ⟨5000, 10000, 900, 1000⟩ = some .exemptIndex := by decide
example : doubleTenStatus .ordinary ⟨0, 0, 0, 0⟩ = none := by decide
example : doubleTenStatus .ordinary ⟨0, 10000, 2000, 1000⟩ = none := by decide
example : doubleTenStatus .fullIndexReplication ⟨0, 0, 2000, 0⟩ = none := by decide
example : item4Status .ordinary .other ⟨1001, 0, 10000, false⟩ = some .exceedsLimit := by decide
example : item4Status .ordinary .fundOfFunds ⟨9000, 0, 10000, false⟩ = some .notApplicable := by decide
example : item4Status .specialOther .other ⟨9000, 0, 10000, false⟩ = some .reviewSpecial := by decide
example : item5Status .ordinary .fundOfFunds ⟨0, 2000, 10000, false⟩ = some .withinLimit := by decide
example : leverageStatus .ordinary 14000 10000 = some .withinLimit := by decide
example : leverageStatus .ordinary 14001 10000 = some .exceedsLimit := by decide
example : leverageStatus .ordinary 5000 10000 = none := by decide
example : leverageStatus .ordinary 0 0 = none := by decide
example : liquidityStatus true false 499 10000 = some .shortfall := by decide
example : liquidityStatus true false 500 10000 = some .compliant := by decide
example : liquidityStatus false false 0 10000 = some .notOpenEnd := by decide
example : liquidityStatus true true 0 10000 = some .specialExempt := by decide
example : liquidityStatus true false 0 0 = none := by decide

end CnLaw.Semantics.SecuritiesFunds.InvestmentLimits
