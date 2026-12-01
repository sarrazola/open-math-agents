import OMAStatements.S_mo_379382

-- Problem: double roots of a complex quadratic
-- Upstream: statements/mo-379382.lean (declaration OMA.S_mo_379382.main)
-- b^2 - 4ac = (b + 2ar)(2ar + b) - 4a(ar^2 + br + c); conversely r = -b/(2a) works.

theorem OMA.solution : type_of% @OMA.S_mo_379382.main := by
  intro a b c ha
  constructor
  · rintro ⟨r, h1, h2⟩
    linear_combination (-4 * a) * h1 + (b + 2 * a * r) * h2
  · intro h
    have hr : 2 * a * (-b / (2 * a)) = -b := by field_simp
    refine ⟨-b / (2 * a), ?_, by rw [hr]; ring⟩
    have h4 : (4 * a) * (a * (-b / (2 * a)) ^ 2 + b * (-b / (2 * a)) + c) = 0 := by
      linear_combination (2 * a * (-b / (2 * a)) + b) * hr - h
    exact (mul_eq_zero.mp h4).resolve_left (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) ha)
