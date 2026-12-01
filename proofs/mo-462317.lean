import OMAStatements.S_mo_462317

-- Lattice part: a = a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) = a ⊓ c ≤ c.
-- Integer part: coprimality gives a ∣ c from a ∣ b * c; c ∣ lcm b c and lcm b c ∣ b * c.

theorem OMA.solution : type_of% @OMA.S_mo_462317.main := by
  refine ⟨fun a b c hab h => ?_, fun a b c hg => ?_⟩
  · have h1 : a = a ⊓ (b ⊔ c) := (inf_eq_left.mpr h).symm
    rw [h1, inf_sup_left, hab, bot_sup_eq]
    exact inf_le_right
  · have key : a ∣ b * c → a ∣ c := fun h => Int.dvd_of_dvd_mul_right_of_gcd_one h hg
    refine ⟨⟨fun h => (key h).trans (Int.dvd_lcm_right b c), fun h => h.trans ?_⟩, key⟩
    rw [Int.coe_lcm]
    exact lcm_dvd (dvd_mul_right b c) (dvd_mul_left c b)
