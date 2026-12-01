import OMAStatements.S_mo_491712

-- Problem: anisotropy of the canonical involution on a group algebra
-- Upstream: statements/mo-491712.lean (declaration OMA.S_mo_491712.main)
-- The coefficient of the identity in groupStar a * a is the sum over g of
-- star (a g) * a g, obtained by pairing g inverse with g. If the product
-- vanishes, so does this sum, hence every coefficient of a.

open scoped MonoidAlgebra
open OMA.S_mo_491712

theorem OMA.solution : type_of% @OMA.S_mo_491712.main := by
  intro K G _ _ _ _ hK a ha
  classical
  have h1 : (groupStar a * a).coeff 1 = ∑ g, star (a.coeff g) * a.coeff g := by
    rw [MonoidAlgebra.coeff_mul_antidiag (groupStar a) a 1
      ((Finset.univ : Finset G).map
        ⟨fun g => (g⁻¹, g), fun g h hgh => (Prod.ext_iff.mp hgh).2⟩)]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun g _ => ?_
      show (groupStar a).coeff g⁻¹ * a.coeff g = star (a.coeff g) * a.coeff g
      simp [groupStar]
    · intro p
      obtain ⟨p1, p2⟩ := p
      rw [Finset.mem_map]
      show (∃ g ∈ (Finset.univ : Finset G), (g⁻¹, g) = (p1, p2)) ↔ p1 * p2 = 1
      constructor
      · rintro ⟨g, -, hg⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
        exact inv_mul_cancel g
      · intro h
        refine ⟨p2, Finset.mem_univ _, ?_⟩
        rw [eq_inv_of_mul_eq_one_left h]
  rw [ha] at h1
  simp only [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
  ext g
  simpa using hK G (fun g => a.coeff g) h1.symm g
