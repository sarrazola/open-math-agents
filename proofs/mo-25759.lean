import OMAStatements.S_mo_25759

theorem OMA.solution : type_of% @OMA.S_mo_25759.main := by
  classical
  intro V G x y
  constructor
  · rintro ⟨p⟩ s t h
    have key : ∀ (a b : V) (q : G.Walk a b), s a - t a = s b - t b := by
      intro a b q
      induction q with
      | nil => rfl
      | cons hadj q ih =>
        have e := h hadj
        rw [one_div, one_div, inv_inj, add_right_inj] at e
        have e2 := Real.exp_injective e
        linarith
    have := key x y p
    linarith
  · intro h
    by_contra hn
    let s : V → ℝ := fun v => if G.Reachable x v then 1 else 0
    have hs := h s 0 (by
      intro u v huv
      have hsv : s u = s v := by
        simp only [s]
        by_cases hu : G.Reachable x u
        · rw [if_pos hu, if_pos (hu.trans huv.reachable)]
        · rw [if_neg hu, if_neg (fun hv => hu (hv.trans huv.symm.reachable))]
      simp [hsv])
    simp only [s, Pi.zero_apply, if_pos (SimpleGraph.Reachable.refl x), if_neg hn] at hs
    norm_num at hs
