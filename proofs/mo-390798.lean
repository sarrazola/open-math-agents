import OMAStatements.S_mo_390798

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_390798.main := by
  intro C _ _
  refine ⟨fun h hi => MorphismProperty.IsStableUnderCobaseChange.of_isPushout h hi, ?_⟩
  intro A B i X hi
  exact MorphismProperty.IsStableUnderCobaseChange.of_isPushout (IsPushout.of_coprod_inl_with_id i X) hi
