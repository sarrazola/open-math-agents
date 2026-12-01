import OMAStatements.S_mo_487411
import Mathlib

/-!
# mo-487411: the identity-fiber map `e ↦ e • 1` is a central homomorphism

From `(e • a) * (f • b) = (e * f) • (a * b)` one gets `(e • 1) * b = e • b = b * (e • 1)`,
so `i e := e • 1` is multiplicative and lands in the center.
-/

theorem OMA.solution : type_of% @OMA.S_mo_487411.main := by
  intro E T _ _ _ h
  have hsmul : ∀ (e : E) (b : T), (e • (1 : T)) * b = e • b := by
    intro e b
    calc (e • (1 : T)) * b = (e • (1 : T)) * ((1 : E) • b) := by rw [one_smul]
      _ = (e * 1) • ((1 : T) * b) := h e 1 1 b
      _ = e • b := by rw [mul_one, one_mul]
  have hsmul' : ∀ (e : E) (b : T), b * (e • (1 : T)) = e • b := by
    intro e b
    calc b * (e • (1 : T)) = ((1 : E) • b) * (e • (1 : T)) := by rw [one_smul]
      _ = (1 * e) • (b * (1 : T)) := h 1 e b 1
      _ = e • b := by rw [one_mul, mul_one]
  refine ⟨{ toFun := fun e => e • (1 : T)
            map_one' := one_smul E (1 : T)
            map_mul' := fun e f => by
              show (e * f) • (1 : T) = (e • (1 : T)) * (f • (1 : T))
              rw [hsmul, mul_smul] }, fun e => rfl, ?_⟩
  rintro x ⟨e, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro g
  show g * (e • (1 : T)) = (e • (1 : T)) * g
  rw [hsmul, hsmul']
