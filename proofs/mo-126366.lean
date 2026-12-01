import OMAStatements.S_mo_126366

theorem OMA.solution : type_of% @OMA.S_mo_126366.main := by
  intro p a hp h
  have hc : Nat.Coprime a p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 h)
  have := Nat.ModEq.pow_totient hc
  rwa [Nat.totient_prime hp] at this
