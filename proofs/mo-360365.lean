import OMAStatements.S_mo_360365

namespace P12Aux360365

open Matrix OMA.S_mo_360365

theorem part1 (n : ℕ) (S : Type*) [Fintype S] (A : S → Mat n) (w : S → ℝ) (p : ℝ)
    (hA : ∀ i j, (∑ s, w s * A s i j) = if i = j then 0 else p) :
    (∑ s, w s • laplace (A s)) = p • ((n : ℝ) • (1 : Mat n) - ones n) := by
  ext i j
  have key : ∀ k, ∑ s, w s * A s i k = if i = k then 0 else p := fun k => hA i k
  have hrow : ∑ s, w s * ∑ k, A s i k = ((n : ℝ) - 1) * p := by
    have hc : ∑ s, w s * ∑ k, A s i k = ∑ k, ∑ s, w s * A s i k := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [hc]
    simp_rw [key]
    have h2 : ∑ k : Fin n, (if i = k then (0 : ℝ) else p) =
        ∑ k : Fin n, (p - if i = k then p else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    rw [h2, Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp [Finset.card_univ]
    ring
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, laplace, Matrix.sub_apply, Matrix.diagonal_apply, ones,
    Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [if_true, mul_sub, Finset.sum_sub_distrib, hrow, key, mul_one]
    simp
    ring
  · simp only [hij, if_false, mul_zero, zero_sub]
    have h := key j
    rw [if_neg hij] at h
    simp only [mul_neg, Finset.sum_neg_distrib, h]
    ring

theorem charmat (a b c t : ℝ) :
    (t • (1 : Mat 3) - laplace !![0, a, b; a, 0, c; b, c, 0]) =
      !![t - (a + b), a, b; a, t - (a + c), c; b, c, t - (b + c)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [laplace, Fin.sum_univ_three]

theorem chardet (a b c t : ℝ) :
    (t • (1 : Mat 3) - laplace !![0, a, b; a, 0, c; b, c, 0]).det =
      (t - (a + b)) * ((t - (a + c)) * (t - (b + c)) - c * c) - a * (a * (t - (b + c)) - c * b) +
        b * (a * c - (t - (a + c)) * b) := by
  rw [charmat, Matrix.det_fin_three]
  simp
  ring

theorem part2 (e : Edges) (t : ℝ) : 0 ≤ middle e ∧ middle e ≤ largest e ∧
    (t • 1 - laplace (adjThree e)).det = t * (t - middle e) * (t - largest e) := by
  obtain ⟨a, b, c⟩ := e
  have hA : adjThree (a, b, c) = !![0, edge a, edge b; edge a, 0, edge c; edge b, edge c, 0] := rfl
  rw [hA, chardet]
  cases a <;> cases b <;> cases c <;> norm_num [edge, middle, largest, count] <;> ring

theorem part3 (p : ℝ) : (∑ e : Edges, weight p e * middle e) = 3 * p ^ 2 ∧
    (∑ e : Edges, weight p e * largest e) = 6 * p - 3 * p ^ 2 ∧
    ∀ t : ℝ, (t • 1 - ∑ e : Edges, weight p e • laplace (adjThree e)).det =
      t * (t - 3 * p) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [Fintype.sum_prod_type, Fintype.sum_bool, weight, middle, count]
    ring
  · norm_num [Fintype.sum_prod_type, Fintype.sum_bool, weight, largest, count]
    ring
  · intro t
    have hw : ∀ i j : Fin 3, (∑ e : Edges, weight p e * adjThree e i j) =
        if i = j then 0 else p := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [Fintype.sum_prod_type, weight, adjThree, edge] <;> ring
    rw [part1 3 Edges adjThree (weight p) p hw]
    simp [Matrix.det_fin_three, ones]
    ring

end P12Aux360365

open P12Aux360365 in
theorem OMA.solution : type_of% @OMA.S_mo_360365.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n S _ A w p hA
    exact part1 n S A w p hA
  · intro e t
    exact part2 e t
  · intro p
    exact part3 p
