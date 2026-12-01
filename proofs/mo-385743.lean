import OMAStatements.S_mo_385743

-- Problem: scaling embeddings of the infinite dihedral group
-- Upstream: statements/mo-385743.lean (declaration OMA.S_mo_385743.main)
-- Send r i to r (m * i) and sr i to sr (m * i). The four multiplication cases
-- follow from distributivity, and injectivity holds because ZMod 0 is the
-- integers, an integral domain, so m * i = m * j with m nonzero forces i = j.

theorem OMA.solution : type_of% @OMA.S_mo_385743.main := by
  intro m hm
  have : IsDomain (ZMod 0) := inferInstanceAs (IsDomain ℤ)
  let f : DihedralGroup 0 → DihedralGroup 0 := fun g =>
    match g with
    | DihedralGroup.r i => DihedralGroup.r (m * i)
    | DihedralGroup.sr i => DihedralGroup.sr (m * i)
  let φ : DihedralGroup 0 →* DihedralGroup 0 :=
    { toFun := f
      map_one' := by
        show DihedralGroup.r (m * 0) = DihedralGroup.r 0
        rw [mul_zero]
      map_mul' := by
        intro a b
        cases a <;> cases b <;> simp [f, mul_add, mul_sub] }
  refine ⟨φ, ?_, fun z => rfl, fun z => rfl⟩
  intro a b h
  cases a <;> cases b <;> simp [φ, f, hm] at h ⊢ <;> exact h
