import OMAStatements.S_mo_394425

-- Problem: rewriting two curve equations
-- Upstream: statements/mo-394425.lean (declaration OMA.S_mo_394425.main)
-- Only exponent arithmetic is needed.

theorem OMA.solution : type_of% @OMA.S_mo_394425.main := by
  intro K _ n x y b
  constructor
  · intro h
    rw [← pow_mul, mul_comm n 3]
    exact h
  · intro h
    rw [h, ← pow_mul, mul_comm n 2, sub_add_cancel]
