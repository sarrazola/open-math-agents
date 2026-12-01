import OMAStatements.S_mo_84604

-- Problem: comparing harmonic type sums with sums of minima
-- Upstream: statements/mo-84604.lean (declaration OMA.S_mo_84604.main)
-- Pointwise ab/(a+b) <= min(a,b) <= 2ab/(a+b), then sum; the last part is a one point check.

theorem OMA.solution : type_of% @OMA.S_mo_84604.main := by
  intro X _ a b ha hb
  have pt : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      u * v / (u + v) ≤ min u v ∧ min u v ≤ 2 * (u * v / (u + v)) := by
    intro u v hu hv
    by_cases h0 : u + v = 0
    · have hu0 : u = 0 := by linarith
      have hv0 : v = 0 := by linarith
      subst hu0
      subst hv0
      simp
    · have hp : 0 < u + v := lt_of_le_of_ne (by linarith) (Ne.symm h0)
      constructor
      · rw [div_le_iff₀ hp]
        rcases le_total u v with h | h
        · rw [min_eq_left h]
          nlinarith
        · rw [min_eq_right h]
          nlinarith
      · rw [mul_div_assoc', le_div_iff₀ hp]
        rcases le_total u v with h | h
        · rw [min_eq_left h]
          nlinarith [mul_nonneg hu (sub_nonneg.mpr h)]
        · rw [min_eq_right h]
          nlinarith [mul_nonneg hv (sub_nonneg.mpr h)]
  refine ⟨⟨Finset.sum_le_sum fun x _ => (pt _ _ (ha x) (hb x)).1, ?_⟩, fun c hc => ?_⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => (pt _ _ (ha x) (hb x)).2
  · simp only [Finset.univ_unique, Finset.sum_singleton, min_self]
    norm_num
    linarith
