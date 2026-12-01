import OMAStatements.S_arxiv_2507_13154

-- Problem: doubling in a finite abelian group
-- Upstream: statements/arxiv-2507.13154.lean (declaration OMA.S_arxiv_2507_13154.main)
-- If the order is odd it is coprime to 2, so x |-> 2 x is bijective. If the order is
-- even, Cauchy gives an element of order 2, which doubles to 0 like 0 does. A measurable
-- bijection of a finite discrete space preserves counting measure, since preimages and
-- images have the same cardinality.

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_13154.main := by
  intro A _ _ _ _
  have hiff : Function.Bijective (fun x : A => x + x) ↔ Odd (Fintype.card A) := by
    constructor
    · intro hb
      by_contra hodd
      have h2 : 2 ∣ Fintype.card A := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd)
      obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card 2 h2
      have hx0 : x ≠ 0 := by
        rintro rfl
        rw [addOrderOf_zero] at hx
        omega
      have hxx : x + x = 0 + 0 := by
        rw [add_zero, ← two_nsmul, ← hx, addOrderOf_nsmul_eq_zero]
      exact hx0 (hb.1 hxx)
    · intro hodd
      have hc : (Nat.card A).Coprime 2 := by
        rw [Nat.card_eq_fintype_card]
        exact Nat.coprime_two_right.mpr hodd
      have hfun : (fun x : A => x + x) = (fun x : A => 2 • x) := funext fun x => (two_nsmul x).symm
      rw [hfun]
      exact hc.nsmul_right_bijective
  refine ⟨hiff, fun hodd => ?_⟩
  have hb := hiff.mpr hodd
  have hmeas : Measurable (fun x : A => x + x) := Measurable.of_discrete
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.count_apply hs, Measure.count_apply (hmeas hs)]
  have he : ((fun x : A => x + x) ⁻¹' s).encard = s.encard := by
    calc ((fun x : A => x + x) ⁻¹' s).encard
        = ((fun x : A => x + x) '' ((fun x : A => x + x) ⁻¹' s)).encard :=
          (hb.1.encard_image _).symm
      _ = s.encard := by rw [Set.image_preimage_eq s hb.2]
  rw [he]
