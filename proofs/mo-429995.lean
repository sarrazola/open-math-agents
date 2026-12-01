import OMAStatements.S_mo_429995

-- Problem: trace of a conjugated power
-- Upstream: statements/mo-429995.lean (declaration OMA.S_mo_429995.main)
-- Cyclicity of the trace and Q P = 1.

theorem OMA.solution : type_of% @OMA.S_mo_429995.main := by
  intro n A P Q h k
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]
