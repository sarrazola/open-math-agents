import OMAStatements.S_mo_69495

theorem OMA.solution : type_of% @OMA.S_mo_69495.main := by
  intro p k _ _ Ω _ μ _ B d hd
  refine ⟨fun ω => ?_, fun i => ?_⟩
  · have h1 : (B ω * (B ω).transpose).PosSemidef := by
      have h := Matrix.posSemidef_self_mul_conjTranspose (B ω)
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact Matrix.PosDef.posSemidef_add h1 (Matrix.posDef_diagonal_iff.mpr (hd ω))
  · intro X Y S hX hY hXY
    have hS : S = X + Y := by
      funext ω
      simp [S, X, Y, OMA.S_mo_69495.factorDraw, Matrix.add_apply]
    rw [hS]
    refine ⟨?_, hXY.variance_add hX hY⟩
    simp only [Pi.add_apply]
    exact MeasureTheory.integral_add (hX.integrable one_le_two) (hY.integrable one_le_two)
