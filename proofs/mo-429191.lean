import OMAStatements.S_mo_429191
import Mathlib

/-!
# mo-429191: the sieves on an object of a small category form a small set

A sieve on `X` is determined by its arrows into `X`, so `S ↦ {⟨Y, f⟩ | S.arrows f}` is an injective
map from `Sieve X` into the subsets of the small type `Σ Y, (Y ⟶ X)`.
-/

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_429191.main := by
  intro C _ _ X
  let f : Sieve X → Set (Σ Y : C, Y ⟶ X) := fun S => {p | S.arrows p.2}
  have hf : Function.Injective f := by
    intro S T h
    ext Y g
    have := congrArg (fun s => (⟨Y, g⟩ : Σ Y : C, Y ⟶ X) ∈ s) h
    simpa [f] using this
  exact small_of_injective hf
