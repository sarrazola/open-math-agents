import OMAStatements.S_mo_308475

-- Problem: Lebesgue measure of a half-plane
-- Upstream: statements/mo-308475.lean (declaration OMA.S_mo_308475.main)
-- The product measure of a rectangle is the product of the side measures, here
-- infinity times infinity. A nonzero multiple of infinity is infinity, not 1.

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_308475.main := by
  have h : ((volume : Measure ℝ).prod (volume : Measure ℝ))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) = ⊤ := by
    rw [Measure.prod_prod, Real.volume_Ioi, Real.volume_univ, ENNReal.top_mul_top]
  refine ⟨h, fun c hc => ?_⟩
  rw [h, ENNReal.mul_top hc]
  exact ENNReal.top_ne_one
