import OMAStatements.S_mo_429681

-- Problem: a polynomial divisibility
-- Upstream: statements/mo-429681.lean (declaration OMA.S_mo_429681.main)
-- (2 + 2X - X^2)^2 - (4 + 8X) = X^3 (X - 4).

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_429681.main := by
  exact ⟨Polynomial.X - 4, by ring⟩
