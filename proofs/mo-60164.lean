import OMAStatements.S_mo_60164

theorem OMA.solution : type_of% @OMA.S_mo_60164.main := by
  intro f hf hmap
  have h0 := hmap (Set.left_mem_Icc.2 (zero_le_one : (0 : ℝ) ≤ 1))
  have h1 := hmap (Set.right_mem_Icc.2 (zero_le_one : (0 : ℝ) ≤ 1))
  have hg : ContinuousOn (fun x => f x - x) (Set.Icc 0 1) := hf.sub continuousOn_id
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hg
    (show (0 : ℝ) ∈ Set.Icc (f 1 - 1) (f 0 - 0) from ⟨by linarith [h1.2], by linarith [h0.1]⟩)
  exact ⟨x, hx, by simp only at hgx; linarith⟩
