import OMAStatements.S_mo_321550

theorem OMA.solution : type_of% @OMA.S_mo_321550.main := by
  intro f hf hb z w
  obtain ⟨C, hC⟩ := hb
  refine hf.apply_eq_apply_of_bounded ?_ z w
  rw [isBounded_iff_forall_norm_le]
  exact ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩
