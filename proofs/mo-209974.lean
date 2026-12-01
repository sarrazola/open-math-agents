import OMAStatements.S_mo_209974

-- Problem: a divergent series from an Euler type transform
-- Upstream: statements/mo-209974.lean (declaration OMA.S_mo_209974.main)
-- The first two parts are geometric series, the third is analyticity of an
-- inverse away from its pole. By the binomial theorem row k (1/2) equals
-- (2/3)^k (3/2)^k = 1, and a constant nonzero series is not summable.

open OMA.S_mo_209974

theorem OMA.solution : type_of% @OMA.S_mo_209974.main := by
  have hn : ‖(2 / 3 : ℂ)‖ < 1 := by
    rw [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
    norm_num
  refine ⟨fun s => ?_, fun z hz => hasSum_geometric_of_norm_lt_one hz, fun z hz => ?_, ?_⟩
  · simp only [pow_zero, mul_one]
    have h := hasSum_geometric_of_norm_lt_one hn
    rw [show (1 - 2 / 3 : ℂ)⁻¹ = 3 by norm_num] at h
    exact h
  · exact (analyticAt_const.sub analyticAt_id).inv (sub_ne_zero.mpr (Ne.symm hz))
  · have hrow : ∀ k : ℕ, row k (1 / 2 : ℂ) = 1 := by
      intro k
      unfold row
      have hs : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (1 / 2 : ℂ) ^ j =
          (1 / 2 + 1 : ℂ) ^ k := by
        rw [add_pow]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hs, ← mul_pow]
      norm_num
    rw [show (fun k : ℕ => row k (1 / 2 : ℂ)) = fun _ => (1 : ℂ) from funext hrow]
    intro h
    have ht := h.tendsto_atTop_zero
    rw [tendsto_const_nhds_iff] at ht
    exact one_ne_zero ht
