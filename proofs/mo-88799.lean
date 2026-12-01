import OMAStatements.S_mo_88799

theorem OMA.solution : type_of% @OMA.S_mo_88799.main := by
  intro P hP b f g
  have hf : ∀ (h : (ℝ × ℝ) →ᵃ[ℝ] ℝ) (x : ℝ × ℝ), h x = ∑ i, b.coord i x * h (b i) := by
    intro h x
    conv_lhs => rw [← b.affineCombination_coord_eq_self x]
    rw [Finset.map_affineCombination _ _ _ (b.sum_coord_apply_eq_one x),
      Finset.affineCombination_eq_linear_combination _ _ _ (b.sum_coord_apply_eq_one x)]
    simp [smul_eq_mul]
  have hc : ∀ i, Continuous (b.coord i) := fun i => (b.coord i).continuous_of_finiteDimensional
  have hint : ∀ i j, MeasureTheory.IntegrableOn (fun x => b.coord i x * b.coord j x) P :=
    fun i j => ((hc i).mul (hc j)).continuousOn.integrableOn_compact hP
  have hpt : ∀ x, f x * g x =
      ∑ i, ∑ j, (f (b i) * g (b j)) * (b.coord i x * b.coord j x) := by
    intro x
    rw [hf f x, hf g x, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hpt]
  rw [MeasureTheory.integral_finsetSum _
    (fun i _ => MeasureTheory.integrable_finsetSum _ (fun j _ => (hint i j).const_mul _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_finsetSum _ (fun j _ => (hint i j).const_mul _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact MeasureTheory.integral_const_mul _ _
