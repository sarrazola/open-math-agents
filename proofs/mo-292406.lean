import OMAStatements.S_mo_292406

theorem OMA.solution : type_of% @OMA.S_mo_292406.main := by
  classical
  intro S N hS
  apply Finset.sum_le_sum
  intro x _
  unfold OMA.S_mo_292406.pairsThrough
  split_ifs with hx
  · refine (Finset.card_le_card (t := ({x} ×ˢ S.erase x) ∪ (S.erase x ×ˢ {x})) ?_).trans ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨ha, hb⟩, hne, hcol⟩ := hp
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_erase]
      by_cases h1 : p.1 = x
      · left
        refine ⟨h1, ?_, hb⟩
        intro h2
        exact hne (h1.trans h2.symm)
      · by_cases h2 : p.2 = x
        · right
          exact ⟨⟨h1, ha⟩, h2⟩
        · exact absurd hcol (hS _ ha _ hb _ hx hne h1 h2)
    · refine (Finset.card_union_le _ _).trans (le_of_eq ?_)
      rw [Finset.card_product, Finset.card_product, Finset.card_singleton,
        Finset.card_erase_of_mem hx]
      ring
  · apply Finset.card_le_card_of_injOn (fun p => p.1)
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact hp.1.1
    · intro p hp q hq hpq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
      simp only at hpq
      obtain ⟨⟨ha, hb⟩, hne, hcol1⟩ := hp
      obtain ⟨⟨_, hb'⟩, hne', hcol2⟩ := hq
      refine Prod.ext hpq ?_
      by_contra hbb
      rw [← hpq] at hne' hcol2
      apply hS _ ha _ hb _ hb' hne hne' hbb
      unfold OMA.S_mo_292406.collinear at hcol1 hcol2 ⊢
      have hxa : x ≠ p.1 := fun h => hx (h ▸ ha)
      by_cases hw1 : x.1 - p.1.1 = 0
      · have hw2 : x.2 - p.1.2 ≠ 0 := by
          intro hw2
          apply hxa
          exact Prod.ext (sub_eq_zero.mp hw1) (sub_eq_zero.mp hw2)
        have key : (x.2 - p.1.2) * ((p.2.1 - p.1.1) * (q.2.2 - p.1.2) -
            (p.2.2 - p.1.2) * (q.2.1 - p.1.1)) = 0 := by
          linear_combination (q.2.2 - p.1.2) * hcol1 - (p.2.2 - p.1.2) * hcol2
        have := (mul_eq_zero.mp key).resolve_left hw2
        linarith
      · have key : (x.1 - p.1.1) * ((p.2.1 - p.1.1) * (q.2.2 - p.1.2) -
            (p.2.2 - p.1.2) * (q.2.1 - p.1.1)) = 0 := by
          linear_combination (-(p.2.1 - p.1.1)) * hcol2 + (q.2.1 - p.1.1) * hcol1
        have := (mul_eq_zero.mp key).resolve_left hw1
        linarith
