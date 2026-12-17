import CnLaw.Kernel.Index

/-!
# 同版区段内的“前条”

`previous?` 从左向右扫描。这里从查询点向前找最近的候选，证明两种描述等价。
默认保留所有位置，只有显式要求 `liveOnly` 才跳过非 `inForce` 的位置。
核对清单由调用方独立提供。相符只说明标识和条号序列一致，不能证明原件齐全或判定效力。
-/

namespace CnLaw.ArticleSpan

/-- 版本、区段均非空，条号无重复，外部清单逐项匹配同版同区段的完整顺序。 -/
def OrderMatches (span : ArticleSpan) (evidence : Option (String × String × List ArticleId)) : Prop :=
  span.corpus ≠ "" ∧ span.scope ≠ "" ∧ (span.rows.map Prod.fst).Nodup ∧
    evidence = some (span.corpus, span.scope, span.rows.map Prod.fst)

variable {span : ArticleSpan} {evidence : Option (String × String × List ArticleId)}
  {key prior : ArticleId} {liveOnly : Bool} {left right : List (ArticleId × Status)} {st : Status}

/-- 任一核对条件不满足时，即使条号连续，也不返回前驱。 -/
theorem previous_of_order_mismatch (h : ¬span.OrderMatches evidence) :
    span.previous? evidence key liveOnly = none := by
  simp only [previous?]
  split
  · rfl
  · rename_i allowed
    exact False.elim (h (by simpa [OrderMatches, and_assoc, and_left_comm, and_comm] using allowed))

private theorem go_missing (rows : List (ArticleId × Status)) (h : key ∉ rows.map Prod.fst)
    (prev : Option ArticleId) : previous?.go key liveOnly prev rows = none := by
  induction rows generalizing prev with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨k, s⟩ := row
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [previous?.go, beq_iff_eq]
    split
    · rename_i same
      exact (h.1 (by simp [same])).elim
    · exact ih h.2 _

/-- 查询目标不在区段内时，不能把扫描最后保留的位置当作结果。 -/
theorem previous_of_not_mem (h : key ∉ span.rows.map Prod.fst) :
    span.previous? evidence key liveOnly = none := by
  simp [previous?, go_missing _ h]

-- 已经过的区段中没有目标条号。没有新候选时才沿用之前的 prev。
private theorem go_split (h : key ∉ left.map Prod.fst) (prev : Option ArticleId) :
    previous?.go key liveOnly prev (left ++ (key, st) :: right) =
      ((left.reverse.find? fun r => !liveOnly || r.2 == .inForce).map Prod.fst).or prev := by
  induction left generalizing prev with
  | nil => simp [previous?.go]
  | cons row left ih =>
    obtain ⟨k, s⟩ := row
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.cons_append, previous?.go, beq_iff_eq]
    split
    · rename_i same
      exact (h.1 (by simp [same])).elim
    · rw [ih h.2, List.reverse_cons, List.find?_append, List.find?_singleton, Option.map_or,
        Option.or_assoc]
      cases liveOnly <;> by_cases hs : s = .inForce <;> simp [hs]

/-- 清单相符且已知查询点时，从目标向前找首个合格位置。目标自身的状态不参与筛选。 -/
theorem previous_of_split (h : span.OrderMatches evidence)
    (rows : span.rows = left ++ (key, st) :: right) :
    span.previous? evidence key liveOnly =
      (left.reverse.find? fun r => !liveOnly || r.2 == .inForce).map Prod.fst := by
  obtain ⟨hc, hs, hn, he⟩ := h
  have nd := hn
  rw [rows, List.map_append, List.nodup_append] at nd
  have absent : key ∉ left.map Prod.fst := fun hk =>
    nd.2.2 key hk key (by simp) rfl
  simp [previous?, hc, hs, hn, he]
  rw [rows, go_split absent, Option.or_none]

private theorem split_at_key (h : key ∈ span.rows.map Prod.fst) :
    ∃ left st right, span.rows = left ++ (key, st) :: right := by
  obtain ⟨⟨k, s⟩, hs, rfl⟩ := List.mem_map.mp h
  obtain ⟨xs, ys, e⟩ := List.mem_iff_append.mp hs
  exact ⟨xs, s, ys, e⟩

/-- 核对失败、找不到目标或目标之前没有合格位置时，且仅在这些情形下，查询返回空值。 -/
theorem previous_eq_none_iff :
    span.previous? evidence key liveOnly = none ↔
      ¬span.OrderMatches evidence ∨ key ∉ span.rows.map Prod.fst ∨
        ∃ left st right, span.rows = left ++ (key, st) :: right ∧
          ∀ r ∈ left, liveOnly = true ∧ r.2 ≠ .inForce := by
  by_cases h : span.OrderMatches evidence
  · by_cases hk : key ∈ span.rows.map Prod.fst
    · simp only [h, hk, not_true_eq_false, false_or]
      constructor
      · intro hn
        obtain ⟨xs, s, ys, e⟩ := split_at_key hk
        refine ⟨xs, s, ys, e, ?_⟩
        rw [previous_of_split h e] at hn
        simpa [List.find?_eq_none] using hn
      · rintro ⟨xs, s, ys, e, noCandidate⟩
        rw [previous_of_split h e]
        simpa [List.find?_eq_none] using noCandidate
    · simp [previous_of_not_mem hk, hk]
  · simp [previous_of_order_mismatch h, h]

private theorem nearest_iff :
    (left.reverse.find? fun r => !liveOnly || r.2 == .inForce).map Prod.fst = some prior ↔
      ∃ before s gap, left = before ++ (prior, s) :: gap ∧
        (liveOnly = false ∨ s = .inForce) ∧ ∀ r ∈ gap, liveOnly = true ∧ r.2 ≠ .inForce := by
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨k, s⟩, found, rfl⟩
    obtain ⟨ok, xs, ys, e, skipped⟩ := List.find?_eq_some_iff_append.mp found
    refine ⟨ys.reverse, s, xs.reverse, ?_, ?_, ?_⟩
    · simpa [List.reverse_eq_append_iff] using e
    · simpa using ok
    · simpa using skipped
  · rintro ⟨before, s, gap, rfl, ok, skipped⟩
    refine ⟨(prior, s), List.find?_eq_some_iff_append.mpr ?_, rfl⟩
    exact ⟨by simpa using ok, gap.reverse, before.reverse, by simp, by simpa using skipped⟩

/-- 返回的条号必须出现在目标之前，且中间不能还有合格位置。反过来这些条件也充分。 -/
theorem previous_eq_some_iff :
    span.previous? evidence key liveOnly = some prior ↔
      span.OrderMatches evidence ∧
      ∃ before s gap st right, span.rows = (before ++ (prior, s) :: gap) ++ (key, st) :: right ∧
        (liveOnly = false ∨ s = .inForce) ∧ ∀ r ∈ gap, liveOnly = true ∧ r.2 ≠ .inForce := by
  constructor
  · intro result
    have hn : span.previous? evidence key liveOnly ≠ none := by simp [result]
    simp only [ne_eq, previous_eq_none_iff, not_or, Classical.not_not] at hn
    obtain ⟨xs, st, ys, e⟩ := split_at_key hn.2.1
    rw [previous_of_split hn.1 e, nearest_iff] at result
    obtain ⟨before, s, gap, rfl, ok, skipped⟩ := result
    exact ⟨hn.1, before, s, gap, st, ys, e, ok, skipped⟩
  · rintro ⟨h, before, s, gap, st, ys, e, ok, skipped⟩
    rw [previous_of_split h e, nearest_iff]
    exact ⟨before, s, gap, rfl, ok, skipped⟩

/-- 默认查询紧邻的结构位置。保留、废止等状态也不改变它的相邻性。 -/
theorem previous_structural_iff :
    span.previous? evidence key = some prior ↔
      span.OrderMatches evidence ∧
      ∃ before s st right, span.rows = before ++ (prior, s) :: (key, st) :: right := by
  rw [previous_eq_some_iff]
  constructor
  · rintro ⟨h, before, s, gap, st, right, e, _, skipped⟩
    have empty : gap = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun r hr => Bool.false_ne_true (skipped r hr).1
    exact ⟨h, before, s, st, right, by simpa [empty] using e⟩
  · rintro ⟨h, before, s, st, right, e⟩
    exact ⟨h, before, s, [], st, right, by simpa using e, Or.inl rfl, by simp⟩

/-- 显式查找有效正文时，前驱须为有效位置，且两者之间没有另一有效位置。 -/
theorem previous_live_iff :
    span.previous? evidence key true = some prior ↔
      span.OrderMatches evidence ∧
      ∃ before gap st right, span.rows = before ++ (prior, .inForce) :: (gap ++ (key, st) :: right) ∧
        ∀ r ∈ gap, r.2 ≠ .inForce := by
  rw [previous_eq_some_iff]
  constructor
  · rintro ⟨h, before, s, gap, st, right, e, ok, skipped⟩
    have hs : s = .inForce := ok.resolve_left (by decide)
    exact ⟨h, before, gap, st, right, by simpa [hs] using e, fun r hr => (skipped r hr).2⟩
  · rintro ⟨h, before, gap, st, right, e, skipped⟩
    exact ⟨h, before, .inForce, gap, st, right, by simpa using e, Or.inr rfl,
      fun r hr => ⟨rfl, skipped r hr⟩⟩

end CnLaw.ArticleSpan
