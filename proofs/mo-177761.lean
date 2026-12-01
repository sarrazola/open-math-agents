import OMAStatements.S_mo_177761

-- Problem: finite-field roots and the gcd test
-- Upstream: statements/mo-177761.lean (declaration OMA.S_mo_177761.main)
-- A root a gives X - C a dividing both f and X^q - X; conversely the gcd divides the split polynomial X^q - X, so it splits and has a root.

open Polynomial
theorem OMA.solution : type_of% @OMA.S_mo_177761.main := by
  intro K _ _ _ f
  have hne : (X ^ Fintype.card K - X : K[X]) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card
  have hsp : Splits (X ^ Fintype.card K - X : K[X]) := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card]
    simp
  have hg0 : gcd f (X ^ Fintype.card K - X) ≠ 0 := by
    intro h
    exact hne (zero_dvd_iff.mp (h ▸ gcd_dvd_right f _))
  constructor
  · rintro ⟨a, ha⟩
    have h1 : (X - C a) ∣ f := dvd_iff_isRoot.mpr ha
    have h2 : (X - C a) ∣ (X ^ Fintype.card K - X : K[X]) := by
      apply dvd_iff_isRoot.mpr
      simp [IsRoot, FiniteField.pow_card]
    have h3 := natDegree_le_of_dvd (dvd_gcd h1 h2) hg0
    rw [natDegree_X_sub_C] at h3
    omega
  · intro hpos
    have hs : Splits (gcd f (X ^ Fintype.card K - X)) := hsp.of_dvd hne (gcd_dvd_right _ _)
    obtain ⟨a, ha⟩ := hs.exists_eval_eq_zero (by
      intro h; rw [degree_eq_natDegree hg0] at h; norm_cast at h; omega)
    refine ⟨a, ?_⟩
    obtain ⟨q, hq⟩ := gcd_dvd_left f (X ^ Fintype.card K - X)
    rw [hq, eval_mul, ha, zero_mul]
