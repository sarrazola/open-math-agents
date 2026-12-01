import OMAStatements.S_mo_94884

-- Problem: no unique continuation for C^1 maps of the plane
-- Upstream: statements/mo-94884.lean (declaration OMA.S_mo_94884.main)
-- Choose a ball around x missing U and a smooth bump b on it with b x = 1.
-- Then f + b (z - f x) is C^1, agrees with f on U and takes the value z at x.

open Set Filter

theorem OMA.solution : type_of% @OMA.S_mo_94884.main := by
  intro U x z f hU hf
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  let b : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨fun y => f y + Complex.ofRealCLM (b y) * (z - f x), ?_, ?_, ?_⟩
  · exact hf.add ((Complex.ofRealCLM.contDiff.comp b.contDiff).mul contDiff_const)
  · intro y hy
    have hy' : y ∉ Metric.ball x r := fun h => hball h hy
    have hd : r ≤ dist y x := by
      rw [Metric.mem_ball, not_lt] at hy'
      exact hy'
    have hb : b y = 0 := b.zero_of_le_dist hd
    simp [hb]
  · have hb : b x = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le)
    simp [hb]
