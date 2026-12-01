import OMAStatements.S_mo_291645

-- Problem: a ring identity from orthogonality relations
-- Upstream: statements/mo-291645.lean (declaration OMA.S_mo_291645.main)
-- From a b = b a = 0 one gets a a c = a and c a a = a, hence a c b = c a b = 0 and a c a = a.

theorem OMA.solution : type_of% @OMA.S_mo_291645.main := by
  intro R _ a b c hab hba h1 h2
  have e1 : a * a * c = a := by
    calc a * a * c = a * a * c + a * b * c := by rw [hab, zero_mul, add_zero]
      _ = a * ((a + b) * c) := by noncomm_ring
      _ = a := by rw [h1, mul_one]
  have e2 : c * a * a = a := by
    calc c * a * a = c * a * a + c * b * a := by rw [mul_assoc c b a, hba, mul_zero, add_zero]
      _ = (c * (a + b)) * a := by noncomm_ring
      _ = a := by rw [h2, one_mul]
  have e3 : a * c * b = 0 := by
    calc a * c * b = (c * a * a) * c * b := by rw [e2]
      _ = c * (a * a * c) * b := by noncomm_ring
      _ = c * a * b := by rw [e1]
      _ = 0 := by rw [mul_assoc, hab, mul_zero]
  calc a * c * a = a * c * a + a * c * b := by rw [e3, add_zero]
    _ = a * (c * (a + b)) := by noncomm_ring
    _ = a := by rw [h2, mul_one]
