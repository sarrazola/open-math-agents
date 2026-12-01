import OMAStatements.S_mo_220359

theorem OMA.solution : type_of% @OMA.S_mo_220359.main := by
  refine ⟨fun u v h => ?_, fun u τ hu ht => ?_⟩
  · have hu : u ≠ 0 := by
      rintro rfl
      simp at h
    have hn : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
    refine ⟨hu, ?_, mul_div_cancel₀ v hu⟩
    rw [Complex.div_im, ← sub_div]
    apply div_pos _ hn
    linarith
  · have hn : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
    refine ⟨?_, mul_div_cancel_left₀ τ hu⟩
    rw [Complex.normSq_apply] at hn
    simp only [Complex.mul_im, Complex.mul_re]
    have e : u.re * (u.re * τ.im + u.im * τ.re) - u.im * (u.re * τ.re - u.im * τ.im)
        = (u.re * u.re + u.im * u.im) * τ.im := by ring
    rw [e]
    exact mul_pos hn ht
