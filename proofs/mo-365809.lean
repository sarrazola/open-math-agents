import OMAStatements.S_mo_365809

-- Problem: adjoining a free element to a group or a module
-- Upstream: statements/mo-365809.lean (declaration OMA.S_mo_365809.main)
-- For groups the lift is the coproduct lift of f and the powers of b; it is
-- unique because maps out of a coproduct are fixed on both factors and a map
-- out of the integers is fixed by the image of 1. For modules the lift is the
-- coprod of f and the span map of b, unique by the same reasoning.

theorem OMA.solution : type_of% @OMA.S_mo_365809.main := by
  refine ⟨fun A B _ _ f b => ?_, fun R A B _ _ _ _ _ f b => ?_⟩
  · refine ⟨Monoid.Coprod.lift f (zpowersHom B b),
      ⟨Monoid.Coprod.lift_comp_inl _ _, by simp⟩, ?_⟩
    rintro g ⟨hg1, hg2⟩
    apply Monoid.Coprod.hom_ext
    · rw [hg1, Monoid.Coprod.lift_comp_inl]
    · apply MonoidHom.ext_mint
      simp [hg2]
  · refine ⟨f.coprod (LinearMap.toSpanSingleton R B b),
      ⟨LinearMap.coprod_inl _ _, by simp⟩, ?_⟩
    rintro g ⟨hg1, hg2⟩
    apply LinearMap.prod_ext
    · rw [hg1, LinearMap.coprod_inl]
    · apply LinearMap.ext_ring
      simp [hg2]
