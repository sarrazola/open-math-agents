import OMAStatements.S_oeis_a160480

-- Problem: OEIS A160480, signs of the listed terms
-- Upstream: statements/oeis-a160480.lean (declaration OMA.S_oeis_a160480.main)
-- There are seven values of r; each listed term is checked directly.

open OMA.S_oeis_a160480

theorem OMA.solution : type_of% @OMA.S_oeis_a160480.main := by
  intro r h1 h2
  interval_cases r <;> decide
