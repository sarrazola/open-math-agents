import OMAStatements.S_mo_480666

-- Problem: loops in an oriented matroid
-- Upstream: statements/mo-480666.lean (declaration OMA.S_mo_480666.main)
-- A nonzero multiple of a vector vanishes exactly when the vector does, and a
-- vector vanishes exactly when every linear form kills it. The incidence vector
-- of an arc takes the value 1 at its head unless head and tail coincide.

open OMA.S_mo_480666

theorem OMA.solution : type_of% @OMA.S_mo_480666.main := by
  refine ⟨fun {E V} _ _ v e => ?_, fun {ι} _ tail head => ?_⟩
  · have hz : (∀ F : V →ₗ[ℝ] ℝ, F (v e) = 0) ↔ v e = 0 :=
      Module.forall_dual_apply_eq_zero_iff ℝ (v e)
    rw [hz]
    refine ⟨⟨fun ⟨c, hc, h⟩ => (smul_eq_zero.mp h).resolve_left hc.ne',
        fun h => ⟨1, one_pos, by simp [h]⟩⟩,
      ⟨fun ⟨c, hc, h⟩ => (smul_eq_zero.mp h).resolve_left hc.ne,
        fun h => ⟨-1, by norm_num, by simp [h]⟩⟩⟩
  · constructor
    · intro h
      by_contra hne
      have hh := congrFun h head
      simp [incidence, Ne.symm hne] at hh
    · rintro rfl
      funext j
      simp [incidence]
