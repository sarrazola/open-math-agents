import OMAStatements.S_arxiv_2407_16358

-- Problem: circle subgroups preserving a real line
-- Upstream: statements/arxiv-2407.16358.lean (declaration OMA.S_arxiv_2407_16358.main)
-- If g v = r v with v nonzero then g = r is real of norm 1, so g = 1 or g = -1; conversely v = 1 works.

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_16358.main := by
  intro G
  constructor
  · rintro ⟨v, hv, h⟩ g hg
    obtain ⟨r, hr⟩ := h g hg
    have hgr : (g : ℂ) = r := mul_right_cancel₀ hv hr
    have hn := Circle.norm_coe g
    rw [hgr, Complex.norm_real, Real.norm_eq_abs] at hn
    rcases (abs_eq zero_le_one).mp hn with h1 | h1
    · left
      ext
      simp [hgr, h1]
    · right
      ext
      simp [hgr, h1]
  · intro h
    refine ⟨1, one_ne_zero, fun g hg => ?_⟩
    rcases h g hg with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩
