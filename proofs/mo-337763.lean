import OMAStatements.S_mo_337763

-- Problem: the composite of two inner automorphism maps
-- Upstream: statements/mo-337763.lean (declaration OMA.S_mo_337763.main)
-- In the symmetric group on three letters, conjugating the inner automorphism of
-- the transposition (1 2) by that of (0 1) gives the inner automorphism of a
-- different transposition, so the composite map is not trivial.

theorem OMA.solution : type_of% @OMA.S_mo_337763.main := by
  refine ⟨Equiv.Perm (Fin 3), inferInstance, fun h => ?_⟩
  have h1 := DFunLike.congr_fun h (Equiv.swap 0 1)
  have h2 := DFunLike.congr_fun h1 (MulAut.conj (Equiv.swap (1 : Fin 3) 2))
  have h3 := DFunLike.congr_fun h2 (Equiv.swap 0 1)
  simp only [MonoidHom.comp_apply, MonoidHom.one_apply, MulAut.conj_apply, MulAut.mul_apply,
    MulAut.inv_apply, MulAut.one_apply, MulAut.conj_symm_apply] at h3
  revert h3
  decide
