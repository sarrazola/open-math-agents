import OMAStatements.S_mo_115803

-- Problem: exponential solutions of u_t = u_xx - u_yy
-- Upstream: statements/mo-115803.lean (declaration OMA.S_mo_115803.main)
-- Writing E for the exponential, the equation reads c E = a^2 E - b^2 E,
-- and E is positive, so it holds exactly when c = a^2 - b^2.

theorem OMA.solution : type_of% @OMA.S_mo_115803.main := by
  intro a b c
  dsimp only
  have dt : ∀ x y t : ℝ, deriv (fun s => Real.exp (a * x + b * y + c * s)) t =
      c * Real.exp (a * x + b * y + c * t) := by
    intro x y t
    have h := (((hasDerivAt_id' t).const_mul c).const_add (a * x + b * y)).exp
    rw [h.deriv]
    ring
  have hx1 : ∀ x y t : ℝ, HasDerivAt (fun s => Real.exp (a * s + b * y + c * t))
      (Real.exp (a * x + b * y + c * t) * (a * 1)) x := fun x y t =>
    ((((hasDerivAt_id' x).const_mul a).add_const (b * y)).add_const (c * t)).exp
  have hy1 : ∀ x y t : ℝ, HasDerivAt (fun s => Real.exp (a * x + b * s + c * t))
      (Real.exp (a * x + b * y + c * t) * (b * 1)) y := fun x y t =>
    ((((hasDerivAt_id' y).const_mul b).const_add (a * x)).add_const (c * t)).exp
  have dx : ∀ x y t : ℝ, deriv (deriv (fun s => Real.exp (a * s + b * y + c * t))) x =
      a * (a * Real.exp (a * x + b * y + c * t)) := by
    intro x y t
    have hf : deriv (fun s => Real.exp (a * s + b * y + c * t)) =
        fun s => a * Real.exp (a * s + b * y + c * t) := by
      funext s
      rw [(hx1 s y t).deriv]
      ring
    rw [hf, ((hx1 x y t).const_mul a).deriv]
    ring
  have dy : ∀ x y t : ℝ, deriv (deriv (fun s => Real.exp (a * x + b * s + c * t))) y =
      b * (b * Real.exp (a * x + b * y + c * t)) := by
    intro x y t
    have hf : deriv (fun s => Real.exp (a * x + b * s + c * t)) =
        fun s => b * Real.exp (a * x + b * s + c * t) := by
      funext s
      rw [(hy1 x s t).deriv]
      ring
    rw [hf, ((hy1 x y t).const_mul b).deriv]
    ring
  simp only [dt, dx, dy]
  constructor
  · intro h
    have h0 := h 0 0 0
    have hE := Real.exp_pos (a * 0 + b * 0 + c * 0)
    exact mul_right_cancel₀ hE.ne' (by linear_combination h0)
  · intro hc x y t
    rw [hc]
    ring
