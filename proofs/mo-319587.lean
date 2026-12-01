import OMAStatements.S_mo_319587

-- Problem: local oscillation of a sequence of continuous functions
-- Upstream: statements/mo-319587.lean (declaration OMA.S_mo_319587.main)
-- Shrinking balls only lowers the oscillation, which gives upper
-- semicontinuity. Oscillation zero gives equicontinuity at the centre, and
-- equicontinuity with tolerance e/2 bounds the oscillation on a ball by e.

open OMA.S_mo_319587

theorem OMA.solution : type_of% @OMA.S_mo_319587.main := by
  intro f
  have hmono : ∀ (x r x' s : ℝ), Metric.ball x' s ⊆ Metric.ball x r →
      ballOscillation f x' s ≤ ballOscillation f x r := by
    intro x r x' s h
    unfold ballOscillation
    exact iSup_le fun n => iSup_le fun y => iSup_le fun z =>
      le_iSup_of_le n (le_iSup_of_le ⟨y, h y.2⟩ (le_iSup_of_le ⟨z, h z.2⟩ le_rfl))
  have hle : ∀ (x r : ℝ), 0 < r → localOscillation f x ≤ ballOscillation f x r := by
    intro x r hr
    unfold localOscillation
    exact iInf_le (fun r : {r : ℝ // 0 < r} => ballOscillation f x r) ⟨r, hr⟩
  have hpt : ∀ (x r : ℝ), 0 < r → ∀ (n : ℕ) (y : ℝ), y ∈ Metric.ball x r →
      edist (f n x) (f n y) ≤ ballOscillation f x r := by
    intro x r hr n y hy
    unfold ballOscillation
    exact le_iSup_of_le n
      (le_iSup_of_le ⟨x, Metric.mem_ball_self hr⟩ (le_iSup_of_le ⟨y, hy⟩ le_rfl))
  refine ⟨fun x c hc => ?_, fun x => ?_⟩
  · have hc' := hc
    unfold localOscillation at hc'
    obtain ⟨⟨r, hr⟩, hlt⟩ := iInf_lt_iff.mp hc'
    filter_upwards [Metric.ball_mem_nhds x (half_pos hr)] with x' hx'
    calc localOscillation f x' ≤ ballOscillation f x' (r / 2) := hle x' _ (half_pos hr)
      _ ≤ ballOscillation f x r := hmono _ _ _ _ (fun w hw => by
          rw [Metric.mem_ball] at hw hx' ⊢
          linarith [dist_triangle w x' x])
      _ < c := hlt
  · rw [Metric.nhds_basis_ball.equicontinuousAt_iff uniformity_basis_edist]
    simp only [Set.mem_setOf_eq]
    constructor
    · intro h0 ε hε
      have hlt0 : localOscillation f x < ε := by rw [h0]; exact hε
      unfold localOscillation at hlt0
      obtain ⟨⟨r, hr⟩, hlt⟩ := iInf_lt_iff.mp hlt0
      exact ⟨r, hr, fun y hy i => lt_of_le_of_lt (hpt x r hr i y hy) hlt⟩
    · intro h
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
      obtain ⟨r, hr, hball⟩ :=
        h ((ε : ENNReal) / 2) (ENNReal.half_pos (by exact_mod_cast hε.ne'))
      rw [zero_add]
      refine (hle x r hr).trans ?_
      unfold ballOscillation
      refine iSup_le fun n => iSup_le fun y => iSup_le fun z => ?_
      calc edist (f n y) (f n z) ≤ edist (f n x) (f n y) + edist (f n x) (f n z) :=
            edist_triangle_left _ _ _
        _ ≤ (ε : ENNReal) / 2 + (ε : ENNReal) / 2 :=
            add_le_add (hball y y.2 n).le (hball z z.2 n).le
        _ = ε := ENNReal.add_halves _
