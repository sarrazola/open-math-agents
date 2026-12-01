import OMAStatements.S_oeis_a222066

-- Problem: OEIS A222066, decimal expansion of 1/sqrt(128)
-- Upstream: statements/oeis-a222066.lean (declaration OMA.S_oeis_a222066.main)
-- 128 = 8^2 * 2 gives sqrt 128 = 8 sqrt 2, and (sqrt 2)^2 = 2 gives the reciprocal.

theorem OMA.solution : type_of% @OMA.S_oeis_a222066.main := by
  have h : Real.sqrt 128 = 8 * Real.sqrt 2 := by
    rw [show (128 : ℝ) = 8 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  refine ⟨h, ?_⟩
  rw [h, div_eq_div_iff (by positivity) (by norm_num)]
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
