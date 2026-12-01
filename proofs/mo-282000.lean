import OMAStatements.S_mo_282000

-- Reverse direction by ring. Forward: if a is nonzero take p = 1, q = c / a, r = a, s = b;
-- if a = 0 then b * c = 0 and each case has an explicit factorization.

theorem OMA.solution : type_of% @OMA.S_mo_282000.main := by
  intro K _ a b c d
  constructor
  · intro h
    by_cases ha : a = 0
    · subst ha
      have : b * c = 0 := by rw [← h]; ring
      rcases mul_eq_zero.mp this with hb | hc
      · subst hb
        exact ⟨0, 1, c, d, by ring, by ring, by ring, by ring⟩
      · subst hc
        exact ⟨b, d, 0, 1, by ring, by ring, by ring, by ring⟩
    · refine ⟨1, c / a, a, b, by ring, by ring, by field_simp, ?_⟩
      field_simp
      linear_combination h
  · rintro ⟨p, q, r, s, rfl, rfl, rfl, rfl⟩
    ring
