import OMAStatements.S_mo_368857

theorem OMA.solution : type_of% @OMA.S_mo_368857.main := by
  intro G _ a b gens
  constructor
  · intro h
    have hinj : Function.Injective (FreeGroup.lift gens) := by
      rw [injective_iff_map_eq_one]
      intro x hx
      by_contra hne
      apply h x.toWord FreeGroup.isReduced_toWord
        (fun h0 => hne (FreeGroup.toWord_eq_nil_iff.mp h0))
      rw [FreeGroup.mk_toWord]
      exact hx
    refine ⟨(MonoidHom.ofInjective hinj).trans
      (MulEquiv.subgroupCongr FreeGroup.range_lift_eq_closure), fun i => ?_⟩
    simp [MulEquiv.subgroupCongr_apply, MonoidHom.ofInjective_apply, FreeGroup.lift_apply_of]
  · rintro ⟨e, he⟩ w hw hne hL
    have hext : FreeGroup.lift gens =
        (Subgroup.closure (Set.range gens)).subtype.comp e.toMonoidHom :=
      FreeGroup.ext_hom _ _ (fun i => by simp [FreeGroup.lift_apply_of, he])
    have hinj : Function.Injective (FreeGroup.lift gens) := by
      rw [hext]
      exact Subtype.val_injective.comp e.injective
    have h1 : FreeGroup.mk w = 1 := hinj (by rw [hL, map_one])
    apply hne
    rw [← hw.reduce_eq, ← FreeGroup.toWord_mk, h1, FreeGroup.toWord_one]
