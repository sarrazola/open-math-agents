import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2_H2_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2_H2_R3.H1 := by
  intro c _ _
  refine ⟨1, ?_⟩
  intro a S b u _ _ _ hS _ f hfS hchain _ _ hdiv
  have h0 : f 0 ∈ S := hfS 0 (by norm_num)
  have hp : (f 0).Prime := (hS (f 0) h0).1
  have h32 : 32 ∣ 1 + f 0 := (hchain 0 (by norm_num)).1
  generalize f 0 = p at hp h32 hdiv
  have hp7 : p % 8 = 7 := by omega
  have hp2 : p ≠ 2 := by omega
  haveI := Fact.mk hp
  have hsq : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inr hp7)
  have h20 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h'
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have heul : (2 : ZMod p) ^ (p / 2) = 1 := (ZMod.euler_criterion p h20).mp hsq
  have hneg : (2 : ZMod p) ^ a = -1 := by
    have h' : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    push_cast at h'
    exact eq_neg_of_add_eq_zero_left h'
  have hmodd : Odd (p / 2) := ⟨p / 4, by omega⟩
  have h1 : ((2 : ZMod p) ^ a) ^ (p / 2) = -1 := by rw [hneg, hmodd.neg_one_pow]
  have h2 : ((2 : ZMod p) ^ a) ^ (p / 2) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, heul, one_pow]
  have h3 : (-1 : ZMod p) = 1 := h1.symm.trans h2
  have h4 : (2 : ZMod p) = 0 := by linear_combination -h3
  exact h20 h4
