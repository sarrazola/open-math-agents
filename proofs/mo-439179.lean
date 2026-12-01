import OMAStatements.S_mo_439179

-- A finite metric space is discrete, so each singleton is open and contains a small ball;
-- that ball is the singleton, whose diameter is 0, and 0 to a positive real power is 0.

theorem OMA.solution : type_of% @OMA.S_mo_439179.main := by
  intro X _ _ f hf
  have H : ∀ x : X, ∃ ε > 0, Metric.ball x ε ⊆ {x} := fun x =>
    Metric.isOpen_iff.mp (isOpen_discrete {x}) x rfl
  choose r hr0 hr using H
  have hb : ∀ x, Metric.ball x (r x) = {x} := fun x =>
    Set.Subset.antisymm (hr x) (Set.singleton_subset_iff.mpr (Metric.mem_ball_self (hr0 x)))
  refine ⟨r, fun x => ⟨hr0 x, hb x⟩, ?_⟩
  apply Finset.sum_eq_zero
  intro x _
  rw [hb x, Metric.diam_singleton, Real.zero_rpow (hf x).ne']
