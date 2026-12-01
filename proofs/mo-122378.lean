import OMAStatements.S_mo_122378

namespace P12Aux122378

open OMA.S_mo_122378

def go {X : Type} (f : X → ℝ × X × X) : List Bool → X → ℝ
  | [], x => (f x).1
  | b :: bs, x => go f bs (if b then (f x).2.2 else (f x).2.1)

theorem eval_eq {s t : adouble2Tree} (h : s = t) (l : List Bool) : s l = t l := by
  rw [h]

end P12Aux122378

open OMA.S_mo_122378 P12Aux122378 in
theorem OMA.solution : type_of% @OMA.S_mo_122378.main := by
  intro X f
  refine ⟨fun x => (fun l => go f l x : List Bool → ℝ), ?_, ?_⟩
  · intro x
    rfl
  · intro g hg
    have key : ∀ l x, g x l = go f l x := by
      intro l
      induction l with
      | nil =>
        intro x
        exact congrArg Prod.fst (hg x)
      | cons b bs ih =>
        intro x
        cases b
        · have h1 : (adouble2Unfold (g x)).2.1 = g (f x).2.1 :=
            congrArg (fun p => p.2.1) (hg x)
          have h2 := eval_eq h1 bs
          exact h2.trans (ih _)
        · have h1 : (adouble2Unfold (g x)).2.2 = g (f x).2.2 :=
            congrArg (fun p => p.2.2) (hg x)
          have h2 := eval_eq h1 bs
          exact h2.trans (ih _)
    funext x
    exact funext (fun l => key l x)
