import OMAStatements.S_oeis_a383922

-- Problem: OEIS A383922 at n = 12
-- Upstream: statements/oeis-a383922.lean (declaration OMA.S_oeis_a383922.main)
-- The finite sums of factorial quotients are evaluated directly.

theorem OMA.solution : type_of% @OMA.S_oeis_a383922.main := by
  decide
