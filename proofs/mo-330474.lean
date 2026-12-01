import OMAStatements.S_mo_330474

-- Problem: multiplicativity of sums of two squares over the integers
-- Upstream: statements/mo-330474.lean (declaration OMA.S_mo_330474.main)
-- The Brahmagupta identity, m^2 + n^2 >= 1 for a nonzero integer pair, and solving a 2 by 2 system.

theorem OMA.solution : type_of% @OMA.S_mo_330474.main := by
  intro a b hab
  have hpos : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with h | h
    · have := mul_self_pos.mpr h
      nlinarith [sq_nonneg b]
    · have := mul_self_pos.mpr h
      nlinarith [sq_nonneg a]
  refine ⟨fun m n => by ring, fun m n hmn => ?_, fun m n h1 h2 => ?_⟩
  · have hmn' : 1 ≤ m ^ 2 + n ^ 2 := by
      rcases hmn with h | h
      · have := mul_self_pos.mpr h
        nlinarith [sq_nonneg n]
      · have := mul_self_pos.mpr h
        nlinarith [sq_nonneg m]
    have e : (a * m - b * n) ^ 2 + (b * m + a * n) ^ 2 = (a ^ 2 + b ^ 2) * (m ^ 2 + n ^ 2) := by
      ring
    rw [e]
    nlinarith
  · have hm : (a ^ 2 + b ^ 2) * m = 0 := by linear_combination a * h1 + b * h2
    have hn : (a ^ 2 + b ^ 2) * n = 0 := by linear_combination (-b) * h1 + a * h2
    exact ⟨(mul_eq_zero.mp hm).resolve_left hpos.ne', (mul_eq_zero.mp hn).resolve_left hpos.ne'⟩
