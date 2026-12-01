import OMAStatements.S_mo_481782

namespace P12Aux481782

open OMA.S_mo_481782

variable {L : Type*} [OrthocomplementedLattice L]

theorem anti {a b : L} (h : a ≤ b) : bᶜ ≤ aᶜ := OrthocomplementedLattice.compl_antitone h

theorem cc (a : L) : aᶜᶜ = a := OrthocomplementedLattice.compl_compl a

theorem oc_le_compl_iff {a b : L} : a ≤ bᶜ ↔ b ≤ aᶜ := by
  constructor
  · intro h
    have := anti h
    rwa [cc] at this
  · intro h
    have := anti h
    rwa [cc] at this

theorem oc_compl_sup (a b : L) : (a ⊔ b)ᶜ = aᶜ ⊓ bᶜ := by
  apply le_antisymm
  · exact le_inf (anti le_sup_left) (anti le_sup_right)
  · rw [oc_le_compl_iff]
    refine sup_le ?_ ?_
    · rw [oc_le_compl_iff]; exact inf_le_left
    · rw [oc_le_compl_iff]; exact inf_le_right

theorem oc_compl_inf (a b : L) : (a ⊓ b)ᶜ = aᶜ ⊔ bᶜ := by
  have h := oc_compl_sup aᶜ bᶜ
  rw [cc, cc] at h
  rw [← h, cc]

end P12Aux481782

open P12Aux481782 in
theorem OMA.solution : type_of% @OMA.S_mo_481782.main := by
  intro L _
  constructor
  · intro hOM p q hpq
    unfold OMA.S_mo_481782.Commutes at hpq ⊢
    have hq := hOM (q ⊓ p) q inf_le_left
    have hpc : pᶜ = (pᶜ ⊔ qᶜ) ⊓ (pᶜ ⊔ q) := by
      calc pᶜ = ((p ⊓ q) ⊔ (p ⊓ qᶜ))ᶜ := by rw [← hpq]
        _ = (pᶜ ⊔ qᶜ) ⊓ (pᶜ ⊔ q) := by rw [oc_compl_sup, oc_compl_inf, oc_compl_inf, cc]
    have key : q ⊓ (q ⊓ p)ᶜ = q ⊓ pᶜ := by
      apply le_antisymm
      · refine le_inf inf_le_left ?_
        rw [hpc]
        refine le_inf ?_ ?_
        · calc q ⊓ (q ⊓ p)ᶜ ≤ (q ⊓ p)ᶜ := inf_le_right
            _ = pᶜ ⊔ qᶜ := by rw [oc_compl_inf, sup_comm]
        · exact le_trans inf_le_left le_sup_right
      · exact inf_le_inf_left q (anti inf_le_right)
    rw [key] at hq
    exact hq
  · intro hsym p q hpq
    have hc : OMA.S_mo_481782.Commutes p q := by
      unfold OMA.S_mo_481782.Commutes
      rw [inf_eq_left.mpr hpq, sup_eq_left.mpr inf_le_left]
    have h2 := hsym p q hc
    unfold OMA.S_mo_481782.Commutes at h2
    rwa [inf_eq_right.mpr hpq] at h2
