import OMAStatements.S_mo_489732

-- Problem: explicit description of the boundary of biregular trees
-- Upstream: statements/mo-489732.lean (declaration OMA.S_mo_489732.main)
-- A ray is sent to the labels of its successive children; a digit sequence is
-- sent back to the path built level by level from the root.

open OMA.S_mo_489732

theorem OMA.solution : type_of% @OMA.S_mo_489732.main := by
  intro p q T
  let toFun : Ray T → ((n : ℕ) → Fin (digitCount p q n)) := fun a n =>
    (T.child n (a.1 n)).symm ⟨a.1 (n + 1), a.2.2 n⟩
  let path : ((n : ℕ) → Fin (digitCount p q n)) → (n : ℕ) → T.Level n := fun d n =>
    Nat.rec (motive := fun n => T.Level n) T.root (fun n v => (T.child n v (d n)).1) n
  let invFun : ((n : ℕ) → Fin (digitCount p q n)) → Ray T := fun d =>
    ⟨path d, rfl, fun n => (T.child n (path d n) (d n)).2⟩
  have hleft : ∀ a : Ray T, invFun (toFun a) = a := by
    intro a
    apply Subtype.ext
    funext n
    induction n with
    | zero => exact a.2.1.symm
    | succ n ih =>
      show (T.child n (path (toFun a) n) (toFun a n)).1 = a.1 (n + 1)
      have key : ∀ v (hv : v = a.1 n),
          (T.child n v ((T.child n (a.1 n)).symm ⟨a.1 (n + 1), a.2.2 n⟩)).1
            = a.1 (n + 1) := by
        intro v hv
        subst hv
        rw [Equiv.apply_symm_apply]
      exact key _ ih
  have hright : ∀ d, toFun (invFun d) = d := by
    intro d
    funext n
    exact (T.child n (path d n)).symm_apply_apply (d n)
  refine ⟨⟨toFun, invFun, hleft, hright⟩, fun a n => ?_⟩
  show (T.child n (a.1 n) ((T.child n (a.1 n)).symm ⟨a.1 (n + 1), a.2.2 n⟩)).1 = a.1 (n + 1)
  rw [Equiv.apply_symm_apply]
