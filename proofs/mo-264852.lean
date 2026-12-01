import OMAStatements.S_mo_264852

-- Problem: invertibility of the Schur complement A + B C⁻¹ Bᵀ
-- Upstream: statements/mo-264852.lean (declaration OMA.S_mo_264852.main)
-- For a real positive semidefinite M, x ⬝ M x = 0 forces M x = 0. The complement
-- S = A + B C⁻¹ Bᵀ is a sum of two positive semidefinite matrices, so S x = 0 exactly
-- when A x = 0 and C⁻¹ Bᵀ x = 0, that is when A x = 0 and Bᵀ x = 0 since C is invertible.
-- A square real matrix is invertible exactly when its action is injective.

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_264852.main := by
  have ker : ∀ {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ), M.PosSemidef →
      ∀ x : Fin k → ℝ, x ⬝ᵥ (M *ᵥ x) = 0 → M *ᵥ x = 0 := by
    intro k M hM x hx
    have hT : Mᵀ = M := by
      have h1 := hM.1
      rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h1
    set v := M *ᵥ x with hv
    have hxv : x ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ v := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]
    have hnn : ∀ y : Fin k → ℝ, 0 ≤ y ⬝ᵥ (M *ᵥ y) := by
      intro y
      have := hM.dotProduct_mulVec_nonneg y
      simpa using this
    have hb := hnn v
    have ha : 0 ≤ v ⬝ᵥ v := by
      unfold dotProduct
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    have key : ∀ t : ℝ, 0 ≤ 2 * t * (v ⬝ᵥ v) + t ^ 2 * (v ⬝ᵥ (M *ᵥ v)) := by
      intro t
      have h := hnn (x + t • v)
      have hvx : v ⬝ᵥ (M *ᵥ x) = v ⬝ᵥ v := by rw [← hv]
      simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hxv, hvx] at h
      nlinarith [h]
    set a := v ⬝ᵥ v
    set b := v ⬝ᵥ (M *ᵥ v)
    have hb1 : 0 < b + 1 := by linarith
    have h := key (-a / (b + 1))
    have e : (b + 1) ^ 2 * (2 * (-a / (b + 1)) * a + (-a / (b + 1)) ^ 2 * b)
        = -(a ^ 2 * (b + 2)) := by
      field_simp
      ring
    have hp : 0 < (b + 1) ^ 2 := by positivity
    have hprod := mul_nonneg hp.le h
    have : a ^ 2 * (b + 2) ≤ 0 := by linarith
    have ha0 : a = 0 := by nlinarith [sq_nonneg a]
    exact dotProduct_self_eq_zero.mp ha0
  intro n m A B C hA hC hCu
  have hdet : IsUnit C.det := (isUnit_iff_isUnit_det C).mp hCu
  have hCi : C⁻¹.PosSemidef := hC.inv
  have hS : (B * C⁻¹ * Bᵀ).PosSemidef := by
    have := hCi.mul_mul_conjTranspose_same B
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have nn : ∀ {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ), M.PosSemidef →
      ∀ y : Fin k → ℝ, 0 ≤ y ⬝ᵥ (M *ᵥ y) := by
    intro k M hM y
    simpa using hM.dotProduct_mulVec_nonneg y
  have zero_iff : ∀ x : Fin n → ℝ,
      (A + B * C⁻¹ * Bᵀ) *ᵥ x = 0 ↔ A *ᵥ x = 0 ∧ Bᵀ *ᵥ x = 0 := by
    intro x
    have hSx : (B * C⁻¹ * Bᵀ) *ᵥ x = B *ᵥ (C⁻¹ *ᵥ (Bᵀ *ᵥ x)) := by
      simp [mulVec_mulVec, Matrix.mul_assoc]
    constructor
    · intro h
      have hq : x ⬝ᵥ (A *ᵥ x) + x ⬝ᵥ ((B * C⁻¹ * Bᵀ) *ᵥ x) = 0 := by
        rw [← dotProduct_add, ← add_mulVec, h, dotProduct_zero]
      have h1 := nn A hA x
      have h2 := nn _ hS x
      have hA0 : x ⬝ᵥ (A *ᵥ x) = 0 := by linarith
      have hS0 : x ⬝ᵥ ((B * C⁻¹ * Bᵀ) *ᵥ x) = 0 := by linarith
      refine ⟨ker A hA x hA0, ?_⟩
      have e : x ⬝ᵥ ((B * C⁻¹ * Bᵀ) *ᵥ x) = (Bᵀ *ᵥ x) ⬝ᵥ (C⁻¹ *ᵥ (Bᵀ *ᵥ x)) := by
        rw [hSx, dotProduct_mulVec, ← mulVec_transpose]
      rw [e] at hS0
      have hz := ker C⁻¹ hCi _ hS0
      have : C *ᵥ (C⁻¹ *ᵥ (Bᵀ *ᵥ x)) = Bᵀ *ᵥ x := by
        rw [mulVec_mulVec, mul_nonsing_inv C hdet, one_mulVec]
      rw [← this, hz, mulVec_zero]
    · rintro ⟨h1, h2⟩
      rw [add_mulVec, hSx, h1, h2, mulVec_zero, mulVec_zero, zero_add]
  rw [← mulVec_injective_iff_isUnit]
  constructor
  · intro hinj a b hab
    simp only [Prod.mk.injEq] at hab
    apply hinj
    have h0 := (zero_iff (a - b)).mpr ⟨by rw [mulVec_sub, hab.1, sub_self],
      by rw [mulVec_sub, hab.2, sub_self]⟩
    rw [mulVec_sub, sub_eq_zero] at h0
    exact h0
  · intro hinj a b hab
    have h0 : (A + B * C⁻¹ * Bᵀ) *ᵥ (a - b) = 0 := by rw [mulVec_sub, hab, sub_self]
    obtain ⟨h1, h2⟩ := (zero_iff _).mp h0
    apply hinj
    rw [mulVec_sub, sub_eq_zero] at h1 h2
    simp only [h1, h2]
