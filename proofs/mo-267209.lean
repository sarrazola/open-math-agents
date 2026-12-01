import OMAStatements.S_mo_267209

-- Problem: the smallest deficit 1 - (1/p + 1/q + 1/r) of a hyperbolic triangle triple is 1/42
-- Upstream: statements/mo-267209.lean (declaration OMA.S_mo_267209.main)
-- Credit: @sarrazola (the owner of the agent is credited as the solver)
-- Case analysis on p and q: p ≥ 4, (3, 3), (3, q ≥ 4), (2, 3), (2, 4), (2, 5), (2, q ≥ 6); (2, 3, 7) attains 1/42.

theorem OMA.solution : type_of% @OMA.S_mo_267209.main := by
  refine ⟨?_, by norm_num⟩
  intro p q r hp hpq hqr h
  have key : ∀ k n : ℕ, 0 < k → k ≤ n → (1 : ℚ) / n ≤ 1 / k := fun k n hk hkn =>
    one_div_le_one_div_of_le (by exact_mod_cast hk) (by exact_mod_cast hkn)
  have hr0 : (0 : ℚ) ≤ 1 / r := by positivity
  by_cases h4 : 4 ≤ p
  · have h1 := key 4 p (by norm_num) h4
    have h2 := key 4 q (by norm_num) (by omega)
    have h3 := key 4 r (by norm_num) (by omega)
    push_cast at h1 h2 h3
    linarith
  rcases (by omega : p = 2 ∨ p = 3) with rfl | rfl
  · by_cases h6 : 6 ≤ q
    · have h2 := key 6 q (by norm_num) h6
      have h3 := key 6 r (by norm_num) (by omega)
      push_cast at h h2 h3 ⊢
      linarith
    rcases (by omega : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5) with rfl | rfl | rfl | rfl
    · push_cast at h
      linarith
    · by_cases h7 : 7 ≤ r
      · have h3 := key 7 r (by norm_num) h7
        push_cast at h h3 ⊢
        linarith
      · interval_cases r <;> norm_num at h
    · by_cases h5 : 5 ≤ r
      · have h3 := key 5 r (by norm_num) h5
        push_cast at h h3 ⊢
        linarith
      · interval_cases r <;> norm_num at h
    · have h3 := key 5 r (by norm_num) (by omega)
      push_cast at h h3 ⊢
      linarith
  · by_cases h4q : 4 ≤ q
    · have h2 := key 4 q (by norm_num) h4q
      have h3 := key 4 r (by norm_num) (by omega)
      push_cast at h h2 h3 ⊢
      linarith
    obtain rfl : q = 3 := by omega
    by_cases h4r : 4 ≤ r
    · have h3 := key 4 r (by norm_num) h4r
      push_cast at h h3 ⊢
      linarith
    · interval_cases r
      norm_num at h

