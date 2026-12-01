import OMAStatements.S_mo_220107

-- Problem: recovering coefficients from two evaluations
-- Upstream: statements/mo-220107.lean (declaration OMA.S_mo_220107.main)
-- w = exp(i log 2) is not 1 since sin(log 2) > 0, so the 2 by 2 system has a unique solution.

theorem OMA.solution : type_of% @OMA.S_mo_220107.main := by
  intro A B C D h1 h2
  have h0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlt : Real.log 2 < Real.pi := by linarith [Real.log_two_lt_d9, Real.pi_gt_three]
  have hw : Complex.exp ((Real.log 2 : ℂ) * Complex.I) ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    exact (Real.sin_pos_of_pos_of_lt_pi h0 hlt).ne' him
  have hBD : (B - D) * (Complex.exp ((Real.log 2 : ℂ) * Complex.I) - 1) = 0 := by
    linear_combination h2 - h1
  have hB : B = D := sub_eq_zero.mp ((mul_eq_zero.mp hBD).resolve_right (sub_ne_zero.mpr hw))
  exact ⟨by linear_combination h1 - hB, hB⟩
