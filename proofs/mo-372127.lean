import OMAStatements.S_mo_372127

noncomputable local instance : LieRing OMA.S_mo_372127.WordAlgebra := LieRing.ofAssociativeRing
noncomputable local instance : LieAlgebra ℚ OMA.S_mo_372127.WordAlgebra :=
  LieAlgebra.ofAssociativeAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_372127.main := by
  classical
  have hw2 : ∀ l l' : List Bool, l ≠ l' →
      OMA.S_mo_372127.word l ≠ OMA.S_mo_372127.word l' := by
    intro l l' h e
    exact h (congrArg FreeMonoid.toList e)
  have hs : ∀ (u w : FreeMonoid Bool), u ≠ w → (MonoidAlgebra.single u (1 : ℚ)).coeff w = 0 := by
    intro u w h
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg h]
  have h1 : ∀ (u : FreeMonoid Bool), (MonoidAlgebra.single u (1 : ℚ)).coeff u = 1 := by
    intro u
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_pos rfl]
  have hl : ∀ x : Bool, OMA.S_mo_372127.expand (OMA.S_mo_372127.letter x) =
      MonoidAlgebra.single (OMA.S_mo_372127.word [x]) 1 := by
    intro x
    simp only [OMA.S_mo_372127.expand, OMA.S_mo_372127.letter, FreeLieAlgebra.lift_of_apply,
      MonoidAlgebra.of_apply]
    rfl
  have hb : OMA.S_mo_372127.expand
      ⁅OMA.S_mo_372127.letter true, OMA.S_mo_372127.letter false⁆ =
      MonoidAlgebra.single (OMA.S_mo_372127.word [true, false]) 1 -
        MonoidAlgebra.single (OMA.S_mo_372127.word [false, true]) 1 := by
    rw [LieHom.map_lie, hl, hl, Ring.lie_def, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, mul_one]
    rfl
  have e1 : OMA.S_mo_372127.expand OMA.S_mo_372127.relation₁ =
      MonoidAlgebra.single (OMA.S_mo_372127.word [true, false]) 1 -
        MonoidAlgebra.single (OMA.S_mo_372127.word [false, true]) 1 -
        MonoidAlgebra.single (OMA.S_mo_372127.word [false]) 1 := by
    rw [OMA.S_mo_372127.relation₁, map_sub, hb, hl]
  have e2 : OMA.S_mo_372127.expand OMA.S_mo_372127.relation₂ =
      MonoidAlgebra.single (OMA.S_mo_372127.word [true, false]) 1 -
        MonoidAlgebra.single (OMA.S_mo_372127.word [false, true]) 1 -
        MonoidAlgebra.single (OMA.S_mo_372127.word [true]) 1 := by
    rw [OMA.S_mo_372127.relation₂, map_sub, hb, hl]
  have hd : OMA.S_mo_372127.relation₁ - OMA.S_mo_372127.relation₂ =
      OMA.S_mo_372127.letter true - OMA.S_mo_372127.letter false := by
    rw [OMA.S_mo_372127.relation₁, OMA.S_mo_372127.relation₂]
    abel
  have e3 : OMA.S_mo_372127.expand (OMA.S_mo_372127.relation₁ - OMA.S_mo_372127.relation₂) =
      MonoidAlgebra.single (OMA.S_mo_372127.word [true]) 1 -
        MonoidAlgebra.single (OMA.S_mo_372127.word [false]) 1 := by
    rw [hd, map_sub, hl, hl]
  have ne : ∀ (l : List Bool) (w : FreeMonoid Bool), l.length < w.length →
      OMA.S_mo_372127.word l ≠ w := by
    intro l w h hw
    rw [← hw] at h
    exact lt_irrefl _ h
  have wl : ∀ l : List Bool, (OMA.S_mo_372127.word l).length = l.length := fun _ => rfl
  refine ⟨⟨fun w hw => ?_, ⟨OMA.S_mo_372127.word [true, false], rfl, ?_⟩⟩,
    ⟨fun w hw => ?_, ⟨OMA.S_mo_372127.word [true, false], rfl, ?_⟩⟩, ?_, ?_, hd,
    ⟨fun w hw => ?_, ⟨OMA.S_mo_372127.word [true], rfl, ?_⟩⟩⟩
  · rw [e1, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_sub]
    simp only [Finsupp.coe_sub, Pi.sub_apply]
    rw [hs _ _ (ne _ _ (by simp only [List.length_cons, List.length_nil]; omega)), hs _ _ (ne _ _ (by simp only [List.length_cons, List.length_nil]; omega)), hs _ _ (ne _ _ (by simp only [List.length_cons, List.length_nil]; omega))]
    norm_num
  · rw [e1, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_sub]
    simp only [Finsupp.coe_sub, Pi.sub_apply]
    rw [h1, hs _ _ (hw2 _ _ (by decide)), hs _ _ (hw2 _ _ (by decide))]
    norm_num
  · rw [e2, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_sub]
    simp only [Finsupp.coe_sub, Pi.sub_apply]
    rw [hs _ _ (ne _ _ (by simp only [List.length_cons, List.length_nil]; omega)), hs _ _ (ne _ _ (by simp only [List.length_cons, List.length_nil]; omega)), hs _ _ (ne _ _ (by simp only [List.length_cons, List.length_nil]; omega))]
    norm_num
  · rw [e2, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_sub]
    simp only [Finsupp.coe_sub, Pi.sub_apply]
    rw [h1, hs _ _ (hw2 _ _ (by decide)), hs _ _ (hw2 _ _ (by decide))]
    norm_num
  · rw [e1, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_sub]
    simp only [Finsupp.coe_sub, Pi.sub_apply]
    rw [h1, hs _ _ (hw2 _ _ (by decide)), hs _ _ (hw2 _ _ (by decide))]
    norm_num
  · rw [e2, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_sub]
    simp only [Finsupp.coe_sub, Pi.sub_apply]
    rw [h1, hs _ _ (hw2 _ _ (by decide)), hs _ _ (hw2 _ _ (by decide))]
    norm_num
  · rw [e3, MonoidAlgebra.coeff_sub]
    simp only [Finsupp.coe_sub, Pi.sub_apply]
    rw [hs _ _ (ne _ _ (by simp only [List.length_cons, List.length_nil]; omega)), hs _ _ (ne _ _ (by simp only [List.length_cons, List.length_nil]; omega))]
    norm_num
  · rw [e3, MonoidAlgebra.coeff_sub]
    simp only [Finsupp.coe_sub, Pi.sub_apply]
    rw [h1, hs _ _ (hw2 _ _ (by decide))]
    norm_num
