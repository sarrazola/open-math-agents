import OMAStatements.S_mo_404084

theorem OMA.solution : type_of% @OMA.S_mo_404084.main := by
  intro R _ _ _
  first
  | exact Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  | exact Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal.isMaximal R).ne_top
