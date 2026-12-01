import OMAStatements.S_mo_57310

-- Problem: an infinite action of the (2,4,4) triangle group on Z ^ 2
-- Upstream: statements/mo-57310.lean (declaration OMA.S_mo_57310.main)
-- Check each relator pointwise; a b ^ 2 sends (x, y) to (x - 1, y - 1), so induct on n.

theorem OMA.solution : type_of% @OMA.S_mo_57310.main := by
  open OMA.S_mo_57310 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨x, y⟩ <;> simp [a, sq]
  · ext ⟨x, y⟩ <;> simp [b, pow_succ]
  · ext ⟨x, y⟩ <;> simp [a, b, pow_succ] <;> ring
  · intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      simp [a, b, sq]
      ring
