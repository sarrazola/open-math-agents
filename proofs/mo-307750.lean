import OMAStatements.S_mo_307750

-- Problem: a second derivative check
-- Upstream: statements/mo-307750.lean (declaration OMA.S_mo_307750.main)
-- (x + y - 1)^2 has derivative 2 (x + y - 1) and second derivative 2.

theorem OMA.solution : type_of% @OMA.S_mo_307750.main := by
  intro y
  have h1 : deriv (fun x : ℝ => (x + y - 1) ^ 2) = fun x => 2 * (x + y - 1) := by
    funext x
    have h := (((hasDerivAt_id' x).add_const y).sub_const 1).pow 2
    calc deriv (fun x : ℝ => (x + y - 1) ^ 2) x = ↑2 * (x + y - 1) ^ (2 - 1) * 1 := h.deriv
      _ = 2 * (x + y - 1) := by norm_num
  refine ⟨by ring, ?_, by simp⟩
  rw [h1]
  have h := (((hasDerivAt_id' (1 - y)).add_const y).sub_const 1).const_mul 2
  exact h.deriv.trans (by norm_num)
