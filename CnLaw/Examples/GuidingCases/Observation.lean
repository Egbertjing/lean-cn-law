/-! 同一可见输入对应两个不同答案时，无法仅从该输入还原全部答案。 -/

namespace CnLaw.Examples.GuidingCases

/-- Two indistinguishable states with different answers refute every deterministic
    exact classifier using just that observation. No assumption on implementation. -/
theorem observation_limit {X O Y : Type} (observe : X → O) (target : X → Y)
    (x y : X) (same : observe x = observe y) (diff : target x ≠ target y) :
    ¬ ∃ predict : O → Y, ∀ s, predict (observe s) = target s := by
  rintro ⟨predict, correct⟩
  apply diff
  rw [← correct x, ← correct y, same]

end CnLaw.Examples.GuidingCases
