import OMAStatements.S_mo_377322

theorem OMA.solution : type_of% @OMA.S_mo_377322.main := by
  intro R M _ _ _ _ _
  refine ⟨
    { toFun := fun f => ⟨f.1 1, fun r => by
        rw [← f.2.1 r 1, ← f.2.2 1 r, mul_one, one_mul]⟩
      invFun := fun m => ⟨
        { toFun := fun r => r • m.1
          map_zero' := zero_smul R m.1
          map_add' := fun a b => add_smul a b m.1 },
        fun a b => by
          show (a * b) • m.1 = a • (b • m.1)
          rw [mul_smul],
        fun a b => by
          show (a * b) • m.1 = MulOpposite.op b • (a • m.1)
          rw [mul_smul, m.2 b, smul_comm]⟩
      left_inv := fun f => by
        apply Subtype.ext
        apply AddMonoidHom.ext
        intro r
        show r • f.1 1 = f.1 r
        rw [← f.2.1 r 1, mul_one]
      right_inv := fun m => by
        apply Subtype.ext
        show (1 : R) • m.1 = m.1
        rw [one_smul] }, fun f => rfl⟩
