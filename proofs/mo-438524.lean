import OMAStatements.S_mo_438524

theorem OMA.solution : type_of% @OMA.S_mo_438524.main := by
  intro p hp
  haveI := Fact.mk hp
  exact IsCyclic.exists_generator
