import OMAStatements.S_mo_187194

-- Problem: row-finite infinite matrices as endomorphisms
-- Upstream: statements/mo-187194.lean (declaration OMA.S_mo_187194.main)
-- The action of M sends the basis vector at i to the row M i, and a linear map
-- of finitely supported functions is determined by the images of basis vectors.
-- This gives bijectivity, additivity, the composition law and the identity.

open OMA.S_mo_187194

theorem OMA.solution : type_of% @OMA.S_mo_187194.main := by
  intro ι R _
  have key : ∀ (M : RowFinite ι R) (i : ι), rowAction M (Finsupp.single i 1) = M i := by
    intro M i
    simp [rowAction, Finsupp.linearCombination_single]
  refine ⟨⟨fun M N h => ?_, fun f => ?_⟩, fun M N => ?_, fun M N => ?_, ?_⟩
  · funext i
    have hi := congrArg (fun φ : Module.End R (ι →₀ R) => φ (Finsupp.single i 1)) h
    simp only [key] at hi
    exact hi
  · refine ⟨fun i => f (Finsupp.single i 1), Finsupp.lhom_ext fun i b => ?_⟩
    show Finsupp.linearCombination R _ (Finsupp.single i b) = f (Finsupp.single i b)
    rw [Finsupp.linearCombination_single, ← map_smul, Finsupp.smul_single_one]
  · refine Finsupp.lhom_ext fun i b => ?_
    simp [rowAction, Finsupp.linearCombination_single, smul_add]
  · refine Finsupp.lhom_ext fun i b => ?_
    simp [rowAction, rowProduct, Finsupp.linearCombination_single]
  · refine Finsupp.lhom_ext fun i b => ?_
    simp [rowAction, Finsupp.linearCombination_single, Finsupp.smul_single_one]
