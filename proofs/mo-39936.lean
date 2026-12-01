import OMAStatements.S_mo_39936

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_39936.main := by
  intro C _ E IsLine p q ⟨e, he⟩
  refine ⟨e, he, fun e' he' => ?_⟩
  have := p.epi
  exact Iso.ext ((cancel_epi p.quotient).1 (he'.trans he.symm))
