import OMAStatements.S_mo_131182

theorem OMA.solution : type_of% @OMA.S_mo_131182.main := by
  classical
  intro m n hn A b
  have key : ∀ x, OMA.S_mo_131182.objective A b x = (OMA.S_mo_131182.count A b x : ℝ) := by
    intro x
    unfold OMA.S_mo_131182.objective OMA.S_mo_131182.count
    rw [Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold OMA.S_mo_131182.Satisfies
    split_ifs with h1 h2 h2
    · exfalso
      linarith
    · rfl
    · rfl
    · exfalso
      push_neg at h1 h2
      linarith
  have hiff : ∀ x y, OMA.S_mo_131182.objective A b y ≤ OMA.S_mo_131182.objective A b x ↔
      OMA.S_mo_131182.count A b y ≤ OMA.S_mo_131182.count A b x := by
    intro x y
    rw [key, key]
    exact Nat.cast_le
  have hle : ∀ y, OMA.S_mo_131182.count A b y ≤ m := by
    intro y
    unfold OMA.S_mo_131182.count
    exact (Finset.card_filter_le _ _).trans (by simp)
  let x0 : Fin n → ℝ := Pi.single (⟨0, hn⟩ : Fin n) 1
  have hx0 : OMA.S_mo_131182.UnitConstraint x0 := by
    unfold OMA.S_mo_131182.UnitConstraint
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · simp [x0]
    · intro j _ hj
      simp [x0, Pi.single_apply, hj]
    · intro h
      exact absurd (Finset.mem_univ _) h
  let P : ℕ → Prop := fun c => ∃ y, OMA.S_mo_131182.UnitConstraint y ∧
    OMA.S_mo_131182.count A b y = c
  have hP : P (Nat.findGreatest P m) := Nat.findGreatest_spec (hle x0) ⟨x0, hx0, rfl⟩
  obtain ⟨x, hx, hcx⟩ := hP
  refine ⟨⟨x, hx, fun y hy => (hiff x y).mpr ?_⟩, fun x' _ => ?_⟩
  · rw [hcx]
    exact Nat.le_findGreatest (hle y) ⟨y, hy, rfl⟩
  · exact forall_congr' fun y => imp_congr_right fun _ => hiff x' y
