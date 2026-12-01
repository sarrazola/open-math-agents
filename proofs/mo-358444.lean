import OMAStatements.S_mo_358444

namespace P12Aux358444

open Matrix OMA.S_mo_358444

theorem hR (t : ℚ) : restriction t = !![-2 * t, 4 - 2 * t; 4 - 2 * t, -8] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [restriction, basis, scaledPotential, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_three] <;> ring

theorem hinv (t : ℚ) (hd : denominator t ≠ 0) :
    (restriction t)⁻¹ = (4 * denominator t)⁻¹ • !![-8, -(4 - 2 * t); -(4 - 2 * t), -2 * t] := by
  apply Matrix.inv_eq_left_inv
  rw [hR]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> (try simp only [denominator]) <;> ring

end P12Aux358444

open Matrix OMA.S_mo_358444 P12Aux358444 in
theorem OMA.solution : type_of% @OMA.S_mo_358444.main := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hR, Matrix.det_fin_two_of]
    norm_num
  · intro t hd
    rw [hinv t hd]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_three, smul_eq_mul]
    fin_cases i <;> fin_cases j <;>
      simp [transition, basis, Matrix.one_apply] <;> field_simp <;>
        (try simp only [denominator]) <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [transition, denominator]
