import OMAStatements.S_mo_422019

theorem OMA.solution : type_of% @OMA.S_mo_422019.main := by
  intro C _ W₁ W₂ _ _ _ _
  let W : CategoryTheory.MorphismProperty C := fun _ _ f =>
    ∀ V : CategoryTheory.MorphismProperty C, OMA.S_mo_422019.IsHomotopical V →
      W₁ ≤ V → W₂ ≤ V → V f
  refine ⟨W, ⟨fun X V hV _ _ => hV.1 X, fun f g h h1 h2 => ⟨?_, ?_, ?_, ?_⟩⟩,
    fun _ _ f hf V _ a _ => a f hf, fun _ _ f hf V _ _ b => b f hf,
    fun V hV a b _ _ f hf => hf V hV a b⟩
  · intro V hV a b; exact (hV.2 f g h (h1 V hV a b) (h2 V hV a b)).1
  · intro V hV a b; exact (hV.2 f g h (h1 V hV a b) (h2 V hV a b)).2.1
  · intro V hV a b; exact (hV.2 f g h (h1 V hV a b) (h2 V hV a b)).2.2.1
  · intro V hV a b; exact (hV.2 f g h (h1 V hV a b) (h2 V hV a b)).2.2.2
