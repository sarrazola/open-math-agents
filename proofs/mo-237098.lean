import OMAStatements.S_mo_237098

-- Problem: infinitely many non-similar rational right triangles with area t(t^2-1)
-- Upstream: statements/mo-237098.lean (declaration OMA.S_mo_237098.main)
-- The identity is a ring computation. With t = n + 3 > 1 the ratio (t^2-1)/(2t)
-- exceeds 1, it increases strictly with n, so its range is infinite.

theorem OMA.solution : type_of% @OMA.S_mo_237098.main := by
  have hmono : StrictMono OMA.S_mo_237098.ratio := by
    apply strictMono_nat_of_lt_succ
    intro n
    unfold OMA.S_mo_237098.ratio
    have h0 : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
    push_cast
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ⟨fun t => by ring, fun n => ?_, hmono,
    Set.infinite_range_of_injective hmono.injective⟩
  unfold OMA.S_mo_237098.ratio
  have h0 : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
  rw [one_lt_div (by positivity)]
  nlinarith
