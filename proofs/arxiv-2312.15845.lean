import OMAStatements.S_arxiv_2312_15845

-- Problem: a bound on a weighted geometric sum
-- Upstream: statements/arxiv-2312.15845.lean (declaration OMA.S_arxiv_2312_15845.main)
-- Induction on T with the invariant S(T) + (2 T^2 + 12 T + 26) (1/4)^T <= 14 for T >= 1;
-- the step reduces to (1/4)^T T^2 / 2 >= 0, and the extra term is nonnegative.

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_15845.main := by
  have key : ∀ T : ℕ, 1 ≤ T →
      (∑ t ∈ Finset.Ico 1 T, ((t : ℝ) + 4) ^ 2 * (1 / 4 : ℝ) ^ t) +
        (2 * (T : ℝ) ^ 2 + 12 * T + 26) * (1 / 4 : ℝ) ^ T ≤ 14 := by
    intro T hT
    induction T, hT using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top hn]
      have hy : 0 < (1 / 4 : ℝ) ^ n := by positivity
      have h2 := mul_nonneg hy.le (sq_nonneg (n : ℝ))
      push_cast
      rw [pow_succ (1 / 4 : ℝ) n]
      nlinarith [hy, h2]
  intro T
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · have h1 := key T hT
    have h2 : 0 ≤ (2 * (T : ℝ) ^ 2 + 12 * T + 26) * (1 / 4 : ℝ) ^ T := by positivity
    linarith
