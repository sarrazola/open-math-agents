import OMAStatements.S_mo_456046

open OMA.S_mo_456046

theorem OMA.solution : type_of% @OMA.S_mo_456046.main := by
  intro n I J h x hx
  have h1 : I (J x) = (-Complex.I) • J x := by
    rw [h, hx, map_smul, neg_smul]
  refine ⟨h1, fun hJ => ?_⟩
  have e1 : I (J x) = -x := by
    rw [hJ, map_smul, hx, smul_smul, Complex.I_mul_I, neg_one_smul]
  have e2 : I (J x) = x := by
    rw [h1, hJ, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hxx : x = -x := e2.symm.trans e1
  have h2 : (2 : ℂ) • x = 0 := by
    rw [two_smul]
    nth_rewrite 2 [hxx]
    exact add_neg_cancel x
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
