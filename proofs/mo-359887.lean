import OMAStatements.S_mo_359887

-- Problem: second-difference bound for a finite Hopf-Lax envelope
-- Upstream: statements/mo-359887.lean (declaration OMA.S_mo_359887.main)
-- Pick i attaining the infimum at x; bound the envelope at x + h and x - h by the
-- i-th quadratic, whose second difference is exactly h ^ 2 / (2 t).

theorem OMA.solution : type_of% @OMA.S_mo_359887.main := by
  intro n a b t x h ht
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf'
    (⟨0, Finset.mem_univ 0⟩ : (Finset.univ : Finset (Fin (n + 1))).Nonempty)
    (fun i => a i + (x - b i) ^ 2 / (4 * t))
  have h0 : OMA.S_mo_359887.envelope n a b t x = a i + (x - b i) ^ 2 / (4 * t) := hi
  have h1 : OMA.S_mo_359887.envelope n a b t (x + h) ≤ a i + (x + h - b i) ^ 2 / (4 * t) :=
    Finset.inf'_le (fun i => a i + (x + h - b i) ^ 2 / (4 * t)) (Finset.mem_univ i)
  have h2 : OMA.S_mo_359887.envelope n a b t (x - h) ≤ a i + (x - h - b i) ^ 2 / (4 * t) :=
    Finset.inf'_le (fun i => a i + (x - h - b i) ^ 2 / (4 * t)) (Finset.mem_univ i)
  have key : (x + h - b i) ^ 2 / (4 * t) + (x - h - b i) ^ 2 / (4 * t)
      - 2 * ((x - b i) ^ 2 / (4 * t)) = h ^ 2 / (2 * t) := by
    field_simp
    ring
  linarith
