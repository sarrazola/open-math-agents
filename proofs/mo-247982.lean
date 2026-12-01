import OMAStatements.S_mo_247982

-- Problem: first power of a prime with a proper factor of p ^ k + 1
-- Upstream: statements/mo-247982.lean (declaration OMA.S_mo_247982.main)
-- For p = 2: 3 and 5 are prime, while 3 divides 9. For odd p: 2 divides p + 1 > 2.

theorem OMA.solution : type_of% @OMA.S_mo_247982.main := by
  intro p hp
  dsimp only
  by_cases h2 : p = 2
  · subst h2
    simp only [if_true]
    refine ⟨⟨⟨by norm_num, 3, by norm_num, by norm_num, by norm_num⟩, ?_⟩,
      3, by norm_num, le_refl _, by norm_num, by norm_num⟩
    rintro k ⟨hk, d, hd1, hd2, hd3⟩
    by_contra hlt
    push_neg at hlt
    interval_cases k <;> norm_num at hd2 <;> interval_cases d <;> norm_num at hd1 hd3
  · simp only [h2, if_false]
    have hodd : Odd p := hp.eq_two_or_odd'.resolve_left h2
    have h3 : 3 ≤ p := by have := hp.two_le; omega
    have hdvd : 2 ∣ p ^ 1 + 1 := by
      rw [pow_one]
      exact even_iff_two_dvd.mp hodd.add_one
    refine ⟨⟨⟨one_pos, 2, by norm_num, by rw [pow_one]; omega, hdvd⟩, fun k hk => hk.1⟩,
      2, by norm_num, by norm_num, by rw [pow_one]; omega, hdvd⟩
