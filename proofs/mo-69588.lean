import OMAStatements.S_mo_69588

-- Problem: the only zero of -x + J arctan x for J <= 0
-- Upstream: statements/mo-69588.lean (declaration OMA.S_mo_69588.main)
-- arctan has the sign of x, so for J <= 0 both terms have the sign of -x.

theorem OMA.solution : type_of% @OMA.S_mo_69588.main := by
  intro J x hJ
  constructor
  · intro h
    by_contra hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have ha : Real.arctan x < 0 := by
        have := Real.arctan_strictMono hlt
        rwa [Real.arctan_zero] at this
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hJ ha.le]
    · have ha : 0 < Real.arctan x := by
        have := Real.arctan_strictMono hgt
        rwa [Real.arctan_zero] at this
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hJ ha.le]
  · rintro rfl
    simp
