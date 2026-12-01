import OMAStatements.S_mo_237409

-- Problem: hemi-semidirect product of racks
-- Upstream: statements/mo-237409.lean (declaration OMA.S_mo_237409.main)
-- The rack axioms for hemiAct follow coordinatewise from those of R and from
-- a (x ◃ y) = a x * a y * (a x)⁻¹. In the group case conjugation by the section
-- of x.right is computed directly; conjugation by x itself agrees with it for
-- every x exactly when every element of the kernel is central.

open scoped Quandles
open OMA.S_mo_237409

theorem OMA.solution : type_of% @OMA.S_mo_237409.main := by
  refine ⟨fun R X _ a => ?_, fun N G _ _ φ => ?_⟩
  · refine ⟨{ act := hemiAct a
              self_distrib := ?_
              invAct := fun x y => ((a x.2 : Equiv.Perm X).symm y.1, x.2 ◃⁻¹ y.2)
              left_inv := ?_
              right_inv := ?_ }, fun x y => rfl⟩
    · intro x y z
      refine Prod.ext ?_ ?_
      · show (a x.2 : Equiv.Perm X) ((a y.2 : Equiv.Perm X) z.1) =
          (a (x.2 ◃ y.2) : Equiv.Perm X) ((a x.2 : Equiv.Perm X) z.1)
        rw [ShelfHom.map_act, Quandle.conj_act_eq_conj]
        simp [Equiv.Perm.mul_apply]
      · exact Shelf.self_distrib
    · intro x y
      refine Prod.ext ?_ ?_
      · exact (a x.2 : Equiv.Perm X).symm_apply_apply y.1
      · exact Rack.left_inv x.2 y.2
    · intro x y
      refine Prod.ext ?_ ?_
      · exact (a x.2 : Equiv.Perm X).apply_symm_apply y.1
      · exact Rack.right_inv x.2 y.2
  · have part1 : ∀ x y : N ⋊[φ] G,
        SemidirectProduct.inr x.right * y * (SemidirectProduct.inr x.right)⁻¹ =
          groupHemiAct φ x y := by
      intro x y
      ext <;> simp [groupHemiAct]
    refine ⟨part1, fun h n y => ?_, fun hc x y => ?_⟩
    · have e : groupHemiAct φ (SemidirectProduct.inl n) y = y := by
        ext <;> simp [groupHemiAct]
      have hy := h (SemidirectProduct.inl n) y
      rw [e] at hy
      exact mul_inv_eq_iff_eq_mul.mp hy
    · rw [← part1 x y]
      have key : ∀ (n : N) (w : N ⋊[φ] G),
          SemidirectProduct.inl n * w * (SemidirectProduct.inl n)⁻¹ = w := fun n w => by
        rw [(hc n w).eq, mul_inv_cancel_right]
      conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right x]
      rw [← key x.left
        (SemidirectProduct.inr x.right * y * (SemidirectProduct.inr x.right)⁻¹)]
      simp only [mul_inv_rev, mul_assoc]
