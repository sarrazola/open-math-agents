import OMAStatements.S_mo_145391

-- Problem: existence of an injective lift of a graph homomorphism
-- Upstream: statements/mo-145391.lean (declaration OMA.S_mo_145391.main)
-- By Hall's marriage theorem the inequalities are equivalent to an injective
-- choice function. Such a choice is a graph homomorphism because candidates of
-- adjacent vertices are adjacent, and it lies over f by the first hypothesis.

theorem OMA.solution : type_of% @OMA.S_mo_145391.main := by
  intro V W X _ _ G H K f π choices h1 h2
  haveI := Fintype.ofFinite V
  rw [Finset.all_card_le_biUnion_card_iff_exists_injective]
  constructor
  · rintro ⟨g, hg, hmem⟩
    exact ⟨⟨g, fun {u v} huv => h2 u v huv _ (hmem u) _ (hmem v)⟩, hg, hmem,
      fun v => h1 v _ (hmem v)⟩
  · rintro ⟨g, hg, hmem, -⟩
    exact ⟨g, hg, hmem⟩
