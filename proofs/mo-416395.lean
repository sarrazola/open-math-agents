import OMAStatements.S_mo_416395

-- Problem: comparison test for inverse fourth powers
-- Upstream: statements/mo-416395.lean (declaration OMA.S_mo_416395.main)
-- From lambda k ^ 2 ≥ k + 1 we get lambda k ^ 4 ≥ (k + 1) ^ 2, so the terms are
-- bounded by 1 / (k + 1) ^ 2, which is summable.

theorem OMA.solution : type_of% @OMA.S_mo_416395.main := by
  intro lambda h
  have hs : Summable (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hs
  · positivity
  · obtain ⟨hp, hk⟩ := h k
    have hk0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    have h4 : ((k : ℝ) + 1) ^ 2 ≤ lambda k ^ 4 := by
      have := mul_le_mul hk hk hk0 (by positivity)
      nlinarith
    push_cast
    exact one_div_le_one_div_of_le (by positivity) h4
