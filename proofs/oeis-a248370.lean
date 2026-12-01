import OMAStatements.S_oeis_a248370

theorem OMA.solution : type_of% @OMA.S_oeis_a248370.main := by
  intro a ⟨h0, h1, hrec⟩ n
  have hP : ∀ m, 1 ≤ m → (a m).Prime ∧ 3 ≤ a m := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [zero_add, h1]
        exact ⟨Nat.prime_three, le_refl _⟩
      · obtain ⟨⟨hp, hlt, _⟩, _⟩ := hrec k hk
        exact ⟨hp, by have := (ih hk).2; omega⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ => ?_, fun h => ?_⟩
    · rw [zero_add, h1, h0]
    · exfalso
      apply h
      rw [h0]
      exact Nat.prime_three
  obtain ⟨hpn, h3⟩ := hP n hn
  have hon := hpn.eq_two_or_odd
  obtain ⟨⟨hq, hlt, hr⟩, hleast⟩ := hrec n hn
  have hqo := hq.eq_two_or_odd
  refine ⟨fun h2 => ?_, fun h2 => ?_⟩
  · have hmod : (a n + 2) % a n = 2 := by
      rw [Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    have hmem : a n + 2 ∈ {p : ℕ | p.Prime ∧ a n < p ∧ (p % a n).Prime} := by
      refine ⟨h2, by omega, ?_⟩
      rw [hmod]
      exact Nat.prime_two
    have hle := hleast hmem
    by_contra hne
    have heq : a (n + 1) = a n + 1 := by omega
    rw [heq] at hq
    rcases hq.eq_two_or_odd with h | h <;> omega
  · by_contra hle
    have hsub : a (n + 1) % a n = (a (n + 1) - a n) % a n := Nat.mod_eq_sub_mod (by omega)
    rcases Nat.lt_or_ge (a (n + 1) - a n) (a n) with hl | hg
    · rw [Nat.mod_eq_of_lt hl] at hsub
      rw [hsub] at hr
      rcases hr.eq_two_or_odd with h | h
      · apply h2
        have h' : a (n + 1) = a n + 2 := by omega
        rw [← h']
        exact hq
      · rcases hqo with h' | h' <;> rcases hon with h'' | h'' <;> omega
    · have h' : a (n + 1) - a n = a n := by omega
      rw [h', Nat.mod_self] at hsub
      rw [hsub] at hr
      exact Nat.not_prime_zero hr
