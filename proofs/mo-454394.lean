import OMAStatements.S_mo_454394

theorem OMA.solution : type_of% @OMA.S_mo_454394.main := by
  intro V _ _ hne n c hc hcyc
  obtain ⟨v⟩ := hne
  refine ⟨fun s => if v ∈ s then c (s.erase v) else 0, ?_, ?_⟩
  · intro s hs
    by_cases hv : v ∈ s
    · simp only [if_pos hv]
      apply hc
      have hpos := Finset.card_pos.mpr ⟨v, hv⟩
      rw [Finset.card_erase_of_mem hv]
      omega
    · simp [hv]
  · intro s
    unfold OMA.S_mo_454394.boundary
    by_cases hv : v ∈ s
    · have h1 : ∀ x ∈ Finset.univ.filter (fun x => x ∉ s),
          (if v ∈ insert x s then c ((insert x s).erase v) else 0) = c (insert x (s.erase v)) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hxv : x ≠ v := fun h => hx (h ▸ hv)
        rw [if_pos (Finset.mem_insert_of_mem hv), Finset.erase_insert_of_ne hxv]
      rw [Finset.sum_congr rfl h1]
      have h2 := hcyc (s.erase v)
      unfold OMA.S_mo_454394.boundary at h2
      have hset : Finset.univ.filter (fun x => x ∉ s.erase v) =
          insert v (Finset.univ.filter (fun x => x ∉ s)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase]
        tauto
      rw [hset, Finset.sum_insert (by simp [hv]), Finset.insert_erase hv] at h2
      have h22 : (2 : ZMod 2) = 0 := rfl
      linear_combination h2 - c s * h22
    · rw [Finset.sum_eq_single v]
      · dsimp only
        rw [if_pos (Finset.mem_insert_self v s), Finset.erase_insert hv]
      · intro x _ hxv
        dsimp only
        rw [if_neg]
        intro hm
        rcases Finset.mem_insert.mp hm with h | h
        · exact hxv h.symm
        · exact hv h
      · intro hvn
        simp [hv] at hvn
