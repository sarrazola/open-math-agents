import OMAStatements.S_mo_337798

theorem OMA.solution : type_of% @OMA.S_mo_337798.main := by
  intro R _
  unfold OMA.S_mo_337798.shift
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
