import OMAStatements.S_mo_46692

-- Problem: derivatives of a quadratic potential
-- Upstream: statements/mo-46692.lean (declaration OMA.S_mo_46692.main)
-- The partial derivatives are the coordinates and the second ones are 1.

theorem OMA.solution : type_of% @OMA.S_mo_46692.main := by
  intro x y
  have d1 : ∀ z, deriv (fun t : ℝ => (t ^ 2 + y ^ 2) / 2) z = z := fun z => by
    have h := ((hasDerivAt_pow 2 z).add_const (y ^ 2)).div_const 2
    rw [h.deriv]
    norm_num
  have d2 : ∀ z, deriv (fun t : ℝ => (x ^ 2 + t ^ 2) / 2) z = z := fun z => by
    have h := ((hasDerivAt_pow 2 z).const_add (x ^ 2)).div_const 2
    rw [h.deriv]
    norm_num
  refine ⟨d1 x, d2 y, ?_, ?_⟩
  · simp only [d1, deriv_id'']
  · simp only [d2, deriv_id'']
