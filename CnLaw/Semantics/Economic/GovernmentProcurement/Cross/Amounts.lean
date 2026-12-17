-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.GovernmentProcurement.System

/-! ## 发现 4　同一份原合同上的两个"百分之十"互不计入

GPL-031(3)：为保证一致性或服务配套，需要继续从原供应商处添购，"添购资金总额不超过
原合同采购金额百分之十"的，可以单一来源采购（Route.topUp）。
GPL-049：合同履行中追加与合同标的相同的货物、工程或服务，"所有补充合同的采购金额
不得超过原合同采购金额的百分之十"（Fulfil.supplementOK / Fulfil.ledger）；
GPR-067(5) 只处罚补充合同超过 10%。两条都以原合同金额为分母，没有一条说另一条的
金额要计入本条上限。另外，单一来源添购达到公开招标数额标准要经财政部门事先批准
（GPL-027、GPR-023，Route.approvalGate），GPL-049 的补充合同没有审批环节。
金额单位统一为最小货币单位，按现有模块约定原合同金额为正。 -/
namespace RuleGauge.Cross

/-- 按字面各算各的：两条通道各用满 10%，合计拿到原合同 1/5，且超过单一账本 10% 上限。 -/
theorem two_caps_stack (o : Nat) (h : 10 ≤ o) :
    Route.topUp o 0 (o/10) true false true = true ∧
    Fulfil.supplementOK o 0 (o/10) true true true true = true ∧
    Fulfil.ledger o 0 [o/10] = true ∧
    o < 10 * (o/10 + o/10) ∧
    Fulfil.ledger o 0 [o/10, o/10] = false := by
  have q : 0 < o/10 := by omega
  refine ⟨?_, ?_, ?_, by omega, ?_⟩
  · simp [Route.topUp, q]; omega
  · simp [Fulfil.supplementOK, Fulfil.additionOK, q]; omega
  · rw [Fulfil.ledger_spec]; simp; omega
  · cases hl : Fulfil.ledger o 0 [o/10, o/10]
    · rfl
    · have := ((Fulfil.ledger_spec o 0 _).mp hl).2
      simp at this
      omega

/-- 同一笔追加（金额达到公开招标数额标准 t）：走单一来源要事先批准，
没有批准就不成立；走补充合同则不经审批即合法。 -/
theorem approval_depends_on_label (o t : Nat) (h : 10 ≤ o) (reach : t ≤ o/10)
    (a : Route.Approval) (none : a.prior true = false) :
    Route.approvalGate .goods (o/10) t .sole a = false ∧
    Fulfil.supplementOK o 0 (o/10) true true true true = true := by
  refine ⟨?_, (two_caps_stack o h).2.1⟩
  rw [Route.threshold_needs_approval (by decide) (by decide) _ _ reach a]
  exact none

/-- 算例：原合同 100 万元（以元计），两条通道各 10 万元，合计 20 万元。 -/
theorem demo_stack :
    Route.topUp 1000000 0 100000 true false true = true ∧
    Fulfil.supplementOK 1000000 0 100000 true true true true = true ∧
    Fulfil.ledger 1000000 0 [100000, 100000] = false := by
  decide

end RuleGauge.Cross
