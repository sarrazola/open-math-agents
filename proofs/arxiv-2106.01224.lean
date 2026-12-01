import OMAStatements.S_arxiv_2106_01224

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_01224.main := by
  intro α
  have inj : ∀ (S A B : Set (Set α)), OMA.S_arxiv_2106_01224.Blocks S → A ⊆ S → B ⊆ S →
      ⋃₀ A = ⋃₀ B → A ⊆ B := by
    intro S A B hS hA hB h s hs
    obtain ⟨x, hx⟩ := hS.1 s (hA hs)
    have hxB : x ∈ ⋃₀ B := h ▸ Set.mem_sUnion_of_mem hx hs
    obtain ⟨t, ht, hxt⟩ := Set.mem_sUnion.mp hxB
    by_contra hne
    have hst : s ≠ t := fun e => hne (e ▸ ht)
    exact Set.disjoint_left.mp (hS.2 s (hA hs) t (hB ht) hst) hx hxt
  have injEq : ∀ (S A B : Set (Set α)), OMA.S_arxiv_2106_01224.Blocks S → A ⊆ S → B ⊆ S →
      (⋃₀ A = ⋃₀ B ↔ A = B) := by
    intro S A B hS hA hB
    constructor
    · intro h
      exact Set.Subset.antisymm (inj S A B hS hA hB h) (inj S B A hS hB hA h.symm)
    · rintro rfl
      rfl
  refine ⟨fun S A B C hS hA hB hC => ⟨?_, ?_, ?_⟩, fun s t => ?_, fun S T => ?_⟩
  · rw [← Set.sUnion_union]
    exact injEq S A (B ∪ C) hS hA (Set.union_subset hB hC)
  · have hdiff : ⋃₀ (B \ C) = ⋃₀ B \ ⋃₀ C := by
      ext x
      simp only [Set.mem_sUnion, Set.mem_diff, not_exists, not_and]
      constructor
      · rintro ⟨s, ⟨hsB, hsC⟩, hxs⟩
        refine ⟨⟨s, hsB, hxs⟩, fun t htC hxt => ?_⟩
        have hst : s ≠ t := fun e => hsC (e ▸ htC)
        exact Set.disjoint_left.mp (hS.2 s (hB hsB) t (hC htC) hst) hxs hxt
      · rintro ⟨⟨s, hsB, hxs⟩, h⟩
        exact ⟨s, ⟨hsB, fun hsC => h s hsC hxs⟩, hxs⟩
    rw [← hdiff]
    exact injEq S A (B \ C) hS hA (fun s hs => hB hs.1)
  · exact not_congr (injEq S A B hS hA hB)
  · ext u
    simp only [OMA.S_arxiv_2106_01224.IntersectingPairs, OMA.S_arxiv_2106_01224.UnorderedProduct,
      Set.mem_setOf_eq]
    constructor
    · rintro ⟨hsub, hmeet, a, b, rfl⟩
      obtain ⟨x, hxu, hxs⟩ := hmeet s (by simp)
      obtain ⟨y, hyu, hyt⟩ := hmeet t (by simp)
      have hsub' : ∀ z ∈ ({a, b} : Set α), z ∈ s ∨ z ∈ t := by
        intro z hz
        have h := hsub hz
        simpa using h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxu hyu
      by_cases hxy : x = y
      · subst hxy
        have hab : ∃ z, ({a, b} : Set α) = {x, z} := by
          rcases hxu with rfl | rfl
          · exact ⟨b, rfl⟩
          · exact ⟨a, Set.pair_comm a x⟩
        obtain ⟨z, hz⟩ := hab
        have hzmem : z ∈ ({a, b} : Set α) := by rw [hz]; simp
        rw [hz]
        rcases hsub' z hzmem with hzs | hzt
        · exact ⟨z, hzs, x, hyt, Set.pair_comm x z⟩
        · exact ⟨x, hxs, z, hzt, rfl⟩
      · have hu : ({a, b} : Set α) = {x, y} := by
          rcases hxu with rfl | rfl <;> rcases hyu with rfl | rfl
          · exact absurd rfl hxy
          · rfl
          · exact Set.pair_comm _ _
          · exact absurd rfl hxy
        exact ⟨x, hxs, y, hyt, hu⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      refine ⟨?_, ?_, a, b, rfl⟩
      · intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact Set.mem_sUnion_of_mem ha (by simp)
        · exact Set.mem_sUnion_of_mem hb (by simp)
      · intro r hr
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
        rcases hr with rfl | rfl
        · exact ⟨a, by simp, ha⟩
        · exact ⟨b, by simp, hb⟩
  · ext u
    simp only [OMA.S_arxiv_2106_01224.ProductUnion, OMA.S_arxiv_2106_01224.UnorderedProduct,
      Set.mem_sUnion, Set.mem_setOf_eq]
    constructor
    · rintro ⟨a, ⟨s, hs, has⟩, b, ⟨t, ht, hbt⟩, rfl⟩
      exact ⟨_, ⟨s, hs, t, ht, rfl⟩, a, has, b, hbt, rfl⟩
    · rintro ⟨_, ⟨s, hs, t, ht, rfl⟩, a, has, b, hbt, rfl⟩
      exact ⟨a, ⟨s, hs, has⟩, b, ⟨t, ht, hbt⟩, rfl⟩
