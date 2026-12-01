import OMAStatements.S_arxiv_2312_15656

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2312_15656.main) := by
  intro H
  have h := H 10 (fun n => if n = 0 then 0 else 10) (fun _ => 0)
    (fun n => if n = 0 then 1 else 0) (by norm_num)
    (by
      intro n hn
      have : n ≠ 0 := by omega
      simp [this])
    (by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · norm_num
      · have h1 : n ≠ 0 := by omega
        simp [h1])
    1 le_rfl
  norm_num at h
