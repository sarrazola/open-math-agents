import OMAStatements.S_mo_176222

-- Problem: strictly monotone self maps of Fin n
-- Upstream: statements/mo-176222.lean (declaration OMA.S_mo_176222.main)
-- A strictly monotone self map of a finite chain is the identity, so each count is 1 and the series is geometric.

open OMA.S_mo_176222
theorem OMA.solution : type_of% @OMA.S_mo_176222.main := by
  have h1 : ∀ n, rowCount n = 1 := by
    intro n
    unfold rowCount
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨id, strictMono_id⟩, fun g =>
      Subtype.ext (funext fun i => le_antisymm g.2.apply_le g.2.le_apply)⟩
  refine ⟨h1, fun q hq => ?_⟩
  simp only [h1, Nat.cast_one, one_mul]
  rw [tsum_geometric_of_norm_lt_one hq, one_div]
