import OMAStatements.S_mo_454369

-- With s = sqrt 2, t = 12 s - 16 is positive, root^4 = t, and t^2 + 32 t - 32 = 0 since s^2 = 2.

theorem OMA.solution : type_of% @OMA.S_mo_454369.main := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have ht : 0 < 12 * Real.sqrt 2 - 16 := by nlinarith
  have h4 : OMA.S_mo_454369.root ^ 4 = 12 * Real.sqrt 2 - 16 := by
    have e1 : OMA.S_mo_454369.root ^ 2 = Real.sqrt (12 * Real.sqrt 2 - 16) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    calc OMA.S_mo_454369.root ^ 4 = (OMA.S_mo_454369.root ^ 2) ^ 2 := by ring
      _ = _ := by rw [e1, Real.sq_sqrt ht.le]
  refine ⟨Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ht), ?_⟩
  have : OMA.S_mo_454369.root ^ 8 = (OMA.S_mo_454369.root ^ 4) ^ 2 := by ring
  rw [this, h4]
  nlinarith [hs]
