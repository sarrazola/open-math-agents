import OMAStatements.S_mo_326146

theorem OMA.solution : type_of% @OMA.S_mo_326146.main := by
  intro n p hn
  let M : Matrix (Fin n) (Fin 10) ℂ := fun i j => OMA.S_mo_326146.monomials (p i) j
  have hk : LinearMap.ker M.mulVecLin ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa using hn
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).mp hk
  refine ⟨c, hc0, fun i => ?_⟩
  have h0 : M.mulVec c = 0 := LinearMap.mem_ker.mp hc
  have h := congrFun h0 i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M] at h
  simpa [mul_comm] using h
