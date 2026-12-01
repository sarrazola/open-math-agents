import OMAStatements.S_mo_363036

theorem OMA.solution : type_of% @OMA.S_mo_363036.main := by
  have hmem : ∀ x : ({0, 1} : Set ℝ), 1 - (x : ℝ) ∈ ({0, 1} : Set ℝ) := by
    rintro ⟨x, hx⟩
    rcases hx with rfl | rfl <;> norm_num
  refine ⟨({0, 1} : Set ℝ), inferInstance, ⟨⟨0, by simp⟩⟩, isCompact_univ,
    fun x => ⟨1 - (x : ℝ), hmem x⟩, ?_, ?_⟩
  · exact (continuous_const.sub continuous_subtype_val).subtype_mk _
  · rintro ⟨x, hx⟩ h
    have h2 := congrArg Subtype.val h
    simp only at h2
    rcases hx with rfl | rfl <;> norm_num at h2
