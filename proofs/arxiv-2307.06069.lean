import OMAStatements.S_arxiv_2307_06069

-- Problem: a 2 by 2 matrix identity
-- Upstream: statements/arxiv-2307.06069.lean (declaration OMA.S_arxiv_2307_06069.main)
-- The m-th power of the unipotent matrix has 2m in the corner; then multiply out.

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_06069.main := by
  have hp : ∀ m : ℕ, (!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) ^ m = !![1, 2 * (m : ℂ); 0, 1] := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  intro m
  rw [hp]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
