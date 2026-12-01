import OMAStatements.S_arxiv_2611_28693
import Mathlib

/-!
# arxiv-2611.28693: the bound for the linear fractional map

`‖1 + t w‖ ≥ 1 - ‖t‖ ‖w‖ ≥ 1 - ‖t‖ r > 0` and `‖1 + s w‖ ≤ 1 + ‖s‖ ‖w‖ ≤ 1 + ‖s‖ r`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_28693.main := by
  intro s t w r hw ht
  have hr : 0 ≤ r := le_trans (norm_nonneg w) hw
  have hden : 0 < 1 - ‖t‖ * r := by linarith
  have htw : ‖t‖ * ‖w‖ ≤ ‖t‖ * r := mul_le_mul_of_nonneg_left hw (norm_nonneg t)
  have hsw : ‖s‖ * ‖w‖ ≤ ‖s‖ * r := mul_le_mul_of_nonneg_left hw (norm_nonneg s)
  have hlow : 1 - ‖t‖ * r ≤ ‖1 + t * w‖ := by
    have h1 : ‖(1 : ℂ)‖ - ‖t * w‖ ≤ ‖1 + t * w‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-(t * w))
      simpa [sub_neg_eq_add, norm_neg] using this
    rw [norm_mul] at h1
    simp only [norm_one] at h1
    linarith
  have hup : ‖1 + s * w‖ ≤ 1 + ‖s‖ * r := by
    have h2 := norm_add_le (1 : ℂ) (s * w)
    rw [norm_mul, norm_one] at h2
    linarith
  rw [norm_div]
  exact div_le_div₀ (by positivity) hup hden hlow
