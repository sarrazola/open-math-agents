import OMAStatements.S_mo_233553

-- Problem: minimum distance of the [I5 | A(K5)] binary code
-- Upstream: statements/mo-233553.lean (declaration OMA.S_mo_233553.main)
-- Finite check over all 32 messages; the message 11000 attains weight four.

open OMA.S_mo_233553
theorem OMA.solution : type_of% @OMA.S_mo_233553.main := by
  refine ⟨by decide, ⟨![1, 1, 0, 0, 0], by decide⟩⟩
