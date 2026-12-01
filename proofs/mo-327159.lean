import OMAStatements.S_mo_327159

theorem OMA.solution : type_of% @OMA.S_mo_327159.main := by
  intro x₁ x₂ y₁ y₂ z₁ z₂
  simp only [Complex.ext_iff, pow_two, Complex.mul_re, Complex.mul_im]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith [h1, h2]
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith [h1, h2]
