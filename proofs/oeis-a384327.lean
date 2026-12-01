import OMAStatements.S_oeis_a384327

-- Problem: OEIS A384327, first three terms
-- Upstream: statements/oeis-a384327.lean (declaration OMA.S_oeis_a384327.main)
-- The reachability lists for n = 1, 2, 3 are tiny and the search is evaluated directly.

theorem OMA.solution : type_of% @OMA.S_oeis_a384327.main := by
  decide
