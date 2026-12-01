import OMAStatements.S_mo_87548

theorem OMA.solution : type_of% @OMA.S_mo_87548.main := by
  intro n
  first
  | exact treesOfNumNodesEq_card_eq_catalan n
  | exact BinaryTree.treesOfNumNodesEq_card_eq_catalan n
