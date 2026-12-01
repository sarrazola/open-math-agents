import OMAStatements.S_mo_124612

theorem OMA.solution : type_of% @OMA.S_mo_124612.main := by
  intro b t hb
  refine ⟨?_, fun ht => ?_⟩
  · have h := ((hasDerivAt_id t).const_mul (-b)).exp
    simp only [id, mul_one] at h
    convert h using 1
    ring
  · rw [abs_of_pos (Real.exp_pos _), Real.log_exp]
    field_simp
