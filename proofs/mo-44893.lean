import OMAStatements.S_mo_44893

-- Problem: Yoneda does not preserve the coproduct of two points in types
-- Upstream: statements/mo-44893.lean (declaration OMA.S_mo_44893.main)
-- Colimits of presheaves are computed pointwise, so evaluating the image of the
-- sum cofan at the empty type would give a coproduct cofan in types. Its two legs
-- land in the one point set of maps from the empty type, so their ranges meet,
-- which is impossible for a coproduct of types.

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_44893.main := by
  intro h
  have l1 := mapIsColimitOfPreservesOfIsColimit (yoneda (C := Type))
    _ _ (Types.binaryCoproductColimit PUnit PUnit)
  have l2 := mapIsColimitOfPreservesOfIsColimit
    ((evaluation Typeᵒᵖ Type).obj (Opposite.op (PEmpty : Type))) _ _ l1
  obtain ⟨-, -, hc⟩ := (Types.binaryCofan_isColimit_iff _).mp ⟨l2⟩
  have hsub : ∀ f g : (PEmpty : Type) ⟶ (PUnit ⊕ PUnit : Type), f = g := by
    intro f g
    ext x
    exact x.elim
  let e : (PEmpty : Type) ⟶ (PUnit : Type) := TypeCat.ofHom PEmpty.elim
  refine Set.disjoint_left.mp hc.disjoint (Set.mem_range_self e) ?_
  exact ⟨e, hsub _ _⟩
