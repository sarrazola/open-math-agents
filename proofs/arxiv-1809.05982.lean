import OMAStatements.S_arxiv_1809_05982

-- Problem: a quadratic expression lies in the square of an ideal
-- Upstream: statements/arxiv-1809.05982.lean (declaration OMA.S_arxiv_1809_05982.main)
-- Substituting the value of eta gives l t^2, and t^2 lies in I^2.

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_05982.main := by
  intro R _ I l η t ht hη
  have e : (1 + t) ^ 2 - (1 + l - η) * (1 + t) + l = l * t ^ 2 := by
    rw [hη]
    ring
  refine ⟨e, ?_⟩
  rw [e]
  exact Ideal.mul_mem_left _ l (Ideal.pow_mem_pow ht 2)
