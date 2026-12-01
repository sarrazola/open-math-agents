import OMAStatements.S_oeis_a089574

-- Problem: OEIS A089574 as first differences of a polynomial in binomials
-- Upstream: statements/oeis-a089574.lean (declaration OMA.S_oeis_a089574.main)
-- Expand every binomial coefficient of m + 1 with Pascal's rule; the difference
-- P (m + 1) - P m is then linear in the binomials of m and equals a (m + 1).

open OMA.S_oeis_a089574

theorem OMA.solution : type_of% @OMA.S_oeis_a089574.main := by
  intro m
  simp only [a, P, Nat.add_sub_cancel, Nat.choose_succ_succ', Nat.choose_zero_right,
    Nat.reduceAdd, zero_add]
  omega
