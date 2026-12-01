import OMAStatements.S_mo_395864

-- Problem: the cut point map on the flat Euclidean plane
-- Upstream: statements/mo-395864.lean (declaration OMA.S_mo_395864.main)
-- The unit sphere contains the first basis vector. For a unit vector v and s > 0
-- the distance from s v to the origin is s, so the set is all positive reals,
-- which is not bounded above.

theorem OMA.solution : type_of% @OMA.S_mo_395864.main := by
  refine ⟨⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩, fun v hv hbdd => ?_⟩
  have hv1 : ‖v‖ = 1 := by simpa using hv
  have hset : {s : ℝ | 0 < s ∧ dist (s • v) (0 : OMA.S_mo_395864.Plane) = s} =
      Set.Ioi 0 := by
    ext s
    simp only [Set.mem_setOf_eq, Set.mem_Ioi, dist_zero_right, norm_smul,
      Real.norm_eq_abs, hv1, mul_one]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, abs_of_pos h⟩
  rw [hset] at hbdd
  exact not_bddAbove_Ioi 0 hbdd
