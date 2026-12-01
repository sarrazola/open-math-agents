import OMAStatements.S_oeis_a138349

-- Problem: OEIS A138349, a Hankel type combination of Catalan numbers
-- Upstream: statements/oeis-a138349.lean (declaration OMA.S_oeis_a138349.main)
-- Odd indices take the else branch. At even indices each quotient of a central
-- binomial coefficient is the corresponding Catalan number.

open OMA.S_oeis_a138349

theorem OMA.solution : type_of% @OMA.S_oeis_a138349.main := by
  intro n
  constructor
  · unfold a
    rw [if_neg (by omega)]
  · unfold a
    rw [if_pos (by omega), show 2 * n / 2 = n by omega]
    simp only [catalan_eq_centralBinom_div]
