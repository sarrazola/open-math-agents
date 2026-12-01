import OMAStatements.S_arxiv_2609_17321

-- Problem: an exponent inequality for superconvergent orders
-- Upstream: statements/arxiv-2609.17321.lean (declaration OMA.S_arxiv_2609_17321.main)
-- Convexity of exp with weights alpha/(alpha+beta) and beta/(alpha+beta), after writing q^s = exp(s log q).

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_17321.main := by
  intro q α β i j hq hα hβ
  have hs : 0 < α + β := by linarith
  have hs' : α + β ≠ 0 := hs.ne'
  have hα' : α ≠ 0 := hα.ne'
  have hβ' : β ≠ 0 := hβ.ne'
  have key := convexOn_exp.2 (Set.mem_univ (Real.log q * (i / α)))
    (Set.mem_univ (Real.log q * (j / β))) (div_nonneg hα.le hs.le) (div_nonneg hβ.le hs.le)
    (by field_simp <;> ring)
  simp only [smul_eq_mul] at key
  have e : α / (α + β) * (Real.log q * (i / α)) + β / (α + β) * (Real.log q * (j / β)) =
      Real.log q * ((i + j) / (α + β)) := by
    field_simp <;> ring
  rw [e] at key
  simp only [Real.rpow_def_of_pos hq]
  calc (α + β) * Real.exp (Real.log q * ((i + j) / (α + β)))
      ≤ (α + β) * (α / (α + β) * Real.exp (Real.log q * (i / α)) +
          β / (α + β) * Real.exp (Real.log q * (j / β))) := mul_le_mul_of_nonneg_left key hs.le
    _ = α * Real.exp (Real.log q * (i / α)) + β * Real.exp (Real.log q * (j / β)) := by
      field_simp <;> ring
