import OMAStatements.S_mo_226692

-- Problem: indices of nested finite index subgroups
-- Upstream: statements/mo-226692.lean (declaration OMA.S_mo_226692.main)
-- Index is multiplicative, so K.index divides the nonzero H.index.

theorem OMA.solution : type_of% @OMA.S_mo_226692.main := by
  intro G _ H K _ h
  exact ⟨Subgroup.index_dvd_of_le h,
    Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) (Subgroup.index_dvd_of_le h)⟩
