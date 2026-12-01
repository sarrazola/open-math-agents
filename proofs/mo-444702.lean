import OMAStatements.S_mo_444702

-- Problem: countable unions of null sets
-- Upstream: statements/mo-444702.lean (declaration OMA.S_mo_444702.main)
-- Countable subadditivity, as in Mathlib.

theorem OMA.solution : type_of% @OMA.S_mo_444702.main := by
  intro X _ μ S
  exact MeasureTheory.measure_iUnion_null_iff.symm
