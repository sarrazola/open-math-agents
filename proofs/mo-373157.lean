import OMAStatements.S_mo_373157

-- Problem: coefficients of a Young symmetrizer type product
-- Upstream: statements/mo-373157.lean (declaration OMA.S_mo_373157.main)
-- Expanding the product gives a sum over triples r q s of single (r q s) (sign q).
-- For fixed r and q the only s with r q s = g is (r q)⁻¹ g, which contributes
-- exactly when it lies in R. Summing over r counts the elements of rowCount.

open scoped MonoidAlgebra
open OMA.S_mo_373157

theorem OMA.solution : type_of% @OMA.S_mo_373157.main := by
  intro n R C g
  classical
  simp only [rowSum, columnSum, signedCount, rowCount, Finset.sum_mul, Finset.mul_sum,
    MonoidAlgebra.single_mul_single, mul_one, one_mul, MonoidAlgebra.coeff_sum,
    MonoidAlgebra.coeff_single, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm, Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r1 _ => ?_
  rw [Finset.sum_filter, Finset.sum_eq_single ((r1 * q)⁻¹ * g)]
  · have hk : r1 * q * ((r1 * q)⁻¹ * g) = g := by group
    by_cases h1 : r1 ∈ R <;> by_cases h2 : (r1 * q)⁻¹ * g ∈ R <;>
      simp only [h1, h2, hk, eq_self_iff_true, if_true, if_false, and_self, and_true,
        true_and, false_and, and_false, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero]
  · intro b _ hb
    have hne : r1 * q * b ≠ g := fun h => hb (by rw [← h]; group)
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h
