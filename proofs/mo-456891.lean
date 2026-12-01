import OMAStatements.S_mo_456891

-- Problem: a double sum over a finite group
-- Upstream: statements/mo-456891.lean (declaration OMA.S_mo_456891.main)
-- For each x the inner sum is a reindexing of the full sum.

theorem OMA.solution : type_of% @OMA.S_mo_456891.main := by
  intro G _ _ f
  have h : ∀ x : G, (∑ y : G, f (x + y)) = ∑ z : G, f z := fun x =>
    Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun y => rfl)
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
