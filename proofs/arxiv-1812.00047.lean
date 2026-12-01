import OMAStatements.S_arxiv_1812_00047

-- Problem: sign expansion of a product over reflected pairs
-- Upstream: statements/arxiv-1812.00047.lean (declaration OMA.S_arxiv_1812_00047.main)
-- Each factor is (1/2)(1/(2x) - 1/(2y)); expand the product with Finset.prod_add.

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_00047.main := by
  intro K _ _ n x y hx hy
  have key : ∀ i, (y i - x i) / (4 * x i * y i) =
      (1 / 2 : K) * (-((1 : K) / (2 * y i)) + (1 : K) / (2 * x i)) := by
    intro i
    have := hx i; have := hy i
    field_simp
    ring
  rw [Finset.prod_congr rfl (fun i _ => key i), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.prod_add]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.prod_neg]
  ring
