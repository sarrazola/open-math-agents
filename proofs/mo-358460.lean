import OMAStatements.S_mo_358460
import Mathlib

/-!
# mo-358460: the Fourier transform of the graph Laplacian `L_w f = Σ_g w(g) (f - f(g⁻¹ ·))`

`fourier (laplacian w f) ρ = ((Σ_g w g) • 1 - fourier w ρ) * fourier f ρ`: expand, split the difference, and
reindex the convolution term by `x = g * y` (`Equiv.mulLeft g`), so that `ρ (g * y) = ρ g * ρ y`.
-/



theorem OMA.solution : type_of% @OMA.S_mo_358460.main := by
  intro G _ _ n _ _ ρ w f
  simp only [OMA.S_mo_358460.fourier, OMA.S_mo_358460.laplacian]
  -- second term: reindex x = g * y
  have hre : ∀ g : G, (∑ x, (w g * f (g⁻¹ * x)) • (ρ x : Matrix n n ℂ)) =
      ∑ y, (w g * f y) • ((ρ g : Matrix n n ℂ) * (ρ y : Matrix n n ℂ)) := by
    intro g
    rw [← Fintype.sum_equiv (Equiv.mulLeft g)
      (fun y => (w g * f (g⁻¹ * (g * y))) • (ρ (g * y) : Matrix n n ℂ)) _ (fun y => rfl)]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [Units.val_mul, map_mul]
  calc (∑ x, (∑ g, w g * (f x - f (g⁻¹ * x))) • (ρ x : Matrix n n ℂ))
      = (∑ x, (∑ g, w g) • (f x • (ρ x : Matrix n n ℂ))) -
          ∑ g, ∑ x, (w g * f (g⁻¹ * x)) • (ρ x : Matrix n n ℂ) := by
        rw [Finset.sum_comm (f := fun g x => (w g * f (g⁻¹ * x)) • (ρ x : Matrix n n ℂ)),
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [smul_smul, ← Finset.sum_smul, ← sub_smul]
        congr 1
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun g _ => ?_
        ring
    _ = ((∑ g, w g) • (1 : Matrix n n ℂ) - ∑ g, w g • (ρ g : Matrix n n ℂ)) *
          ∑ g, f g • (ρ g : Matrix n n ℂ) := by
        rw [Finset.sum_congr rfl fun g _ => hre g, sub_mul, smul_mul_assoc, one_mul, Finset.smul_sum,
          Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [smul_mul_smul_comm]
