import OMAStatements.S_mo_201479

theorem OMA.solution : type_of% @OMA.S_mo_201479.main := by
  refine ⟨fun z h => ?_, fun w h => ?_⟩
  · linear_combination (4 + (8 + 4*z^3)*(z-1)) * h
  · linear_combination 4 * h
