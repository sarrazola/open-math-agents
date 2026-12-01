import OMAStatements.S_oeis_a308344

-- Problem: OEIS A308344, (A001359(n+1)^2 - 1)/24 = A000326(A002822(n))
-- Upstream: statements/oeis-a308344.lean (declaration OMA.S_oeis_a308344.main)
-- Let f 0 = 3 and f i = 6 i - 1 for i >= 1. Every lesser twin prime other than 3 is
-- 5 mod 6, so f is a strictly increasing map whose image contains all lesser twin
-- primes, and for i >= 1 the value f i is a lesser twin prime exactly when i is a twin
-- rank. Comparing counts, the (k+1)-th lesser twin prime is f of the k-th twin rank,
-- and when the k-th twin rank does not exist both sides are 0. Finally
-- ((6m-1)^2 - 1)/24 = m(3m-1)/2.

open OMA.S_oeis_a308344

theorem OMA.solution : type_of% @OMA.S_oeis_a308344.main := by
  classical
  obtain ⟨f, hfdef⟩ : ∃ f : ℕ → ℕ, f = fun i => if i = 0 then 3 else 6 * i - 1 := ⟨_, rfl⟩
  have f0 : f 0 = 3 := by simp [hfdef]
  have fpos : ∀ i, 1 ≤ i → f i = 6 * i - 1 := by
    intro i hi
    simp [hfdef, show i ≠ 0 by omega]
  have hmono : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [f0, fpos 1 le_rfl]
      norm_num
    · rw [fpos n hn, fpos (n + 1) (by omega)]
      omega
  have not4 : ¬ Nat.Prime 4 := by norm_num
  have hmod : ∀ q, IsLesserTwinPrime q → q ≠ 3 → q % 6 = 5 := by
    rintro q ⟨hq, hq2⟩ h3
    have h2 : q ≠ 2 := by
      rintro rfl
      exact not4 hq2
    have hodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left h2
    have h3a : q % 3 ≠ 0 := by
      intro h
      rcases hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
    have h3b : (q + 2) % 3 ≠ 0 := by
      intro h
      rcases hq2.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h'
      · omega
      · have : q = 1 := by omega
        exact hq.one_lt.ne' this
    have hq3 : q % 3 = 2 := by omega
    have h6 : q % 6 < 6 := Nat.mod_lt _ (by norm_num)
    have k2 := Nat.mod_mod_of_dvd q (show 2 ∣ 6 by norm_num)
    have k3 := Nat.mod_mod_of_dvd q (show 3 ∣ 6 by norm_num)
    interval_cases hr : q % 6 <;> omega
  have hrange : ∀ q, IsLesserTwinPrime q → ∃ i, f i = q := by
    intro q hq
    by_cases h3 : q = 3
    · exact ⟨0, by rw [f0, h3]⟩
    · have := hmod q hq h3
      refine ⟨(q + 1) / 6, ?_⟩
      rw [fpos _ (by omega)]
      omega
  have hQ : ∀ i, 1 ≤ i → (IsLesserTwinPrime (f i) ↔ IsTwinRank i) := by
    intro i hi
    rw [fpos i hi]
    unfold IsLesserTwinPrime IsTwinRank
    rw [show 6 * i - 1 + 2 = 6 * i + 1 by omega]
    exact ⟨fun h => ⟨hi, h⟩, fun h => h.2⟩
  have hL3 : IsLesserTwinPrime 3 := ⟨by norm_num, by norm_num⟩
  have hT0 : ¬ IsTwinRank 0 := fun h => absurd h.1 (by norm_num)
  have hcount : ∀ m, Nat.count IsLesserTwinPrime (f m) =
      Nat.count (fun i => IsLesserTwinPrime (f i)) m := by
    intro m
    induction m with
    | zero =>
      rw [f0, Nat.count_zero, Nat.count_eq_card_filter_range, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro x hx
      rw [Finset.mem_range] at hx
      interval_cases x <;> norm_num [IsLesserTwinPrime]
    | succ m ih =>
      rw [Nat.count_succ, ← ih]
      have hlt := hmono (show m < m + 1 by omega)
      obtain ⟨d, hd⟩ : ∃ d, f (m + 1) = f m + (d + 1) := ⟨f (m + 1) - f m - 1, by omega⟩
      have hzero : Nat.count (fun k => IsLesserTwinPrime (f m + (k + 1))) d = 0 := by
        rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k hk hL
        rw [Finset.mem_range] at hk
        obtain ⟨i, hi⟩ := hrange _ hL
        have h1 : f m < f i := by omega
        have h2 : f i < f (m + 1) := by omega
        have h1' := hmono.lt_iff_lt.mp h1
        have h2' := hmono.lt_iff_lt.mp h2
        omega
      rw [hd, Nat.count_add, Nat.count_succ']
      simp only [add_zero]
      rw [hzero, zero_add]
  have hcountQ : ∀ m, Nat.count (fun i => IsLesserTwinPrime (f i)) (m + 1) =
      Nat.count IsTwinRank (m + 1) + 1 := by
    intro m
    have hc : Nat.count (fun k => IsLesserTwinPrime (f (k + 1))) m =
        Nat.count (fun k => IsTwinRank (k + 1)) m := by
      simp only [Nat.count_eq_card_filter_range]
      congr 1
      exact Finset.filter_congr fun k _ => hQ (k + 1) (by omega)
    rw [Nat.count_succ', Nat.count_succ', hc]
    simp [f0, hL3, hT0]
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [A001359, A002822, A000326, Nat.add_sub_cancel]
  by_cases hT : Nat.nth IsTwinRank k = 0
  · have hL : Nat.nth IsLesserTwinPrime (k + 1) = 0 := by
      by_contra hne
      have hmem := Nat.nth_mem_of_ne_zero hne
      have hc := Nat.count_nth (fun hf => Nat.lt_card_toFinset_of_nth_ne_zero hne hf)
      obtain ⟨i, hi⟩ := hrange _ hmem
      rw [← hi, hcount] at hc
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · simp at hc
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [hcountQ] at hc
        have hTi : IsTwinRank (j + 1) := (hQ (j + 1) (by omega)).mp (by rw [hi]; exact hmem)
        have h' := Nat.nth_count hTi
        rw [show Nat.count IsTwinRank (j + 1) = k by omega] at h'
        omega
    rw [hT, hL]
    simp
  · have hmem := Nat.nth_mem_of_ne_zero hT
    have hc := Nat.count_nth (fun hf => Nat.lt_card_toFinset_of_nth_ne_zero hT hf)
    set m := Nat.nth IsTwinRank k with hm
    have hm1 : 1 ≤ m := hmem.1
    obtain ⟨j, hj⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have hLm : IsLesserTwinPrime (f m) := (hQ m hm1).mpr hmem
    have hcL : Nat.count IsLesserTwinPrime (f m) = k + 1 := by
      rw [hcount, hj, hcountQ, ← hj, hc]
    have hnth : Nat.nth IsLesserTwinPrime (k + 1) = f m := by
      rw [← hcL]
      exact Nat.nth_count hLm
    rw [hnth, fpos m hm1]
    have e : (6 * m - 1) ^ 2 - 1 = 12 * (m * (3 * m - 1)) := by
      rw [hj, show 6 * (j + 1) - 1 = 6 * j + 5 by omega, show 3 * (j + 1) - 1 = 3 * j + 2 by omega]
      apply Nat.sub_eq_of_eq_add
      ring
    rw [e, show (24 : ℕ) = 12 * 2 by norm_num, Nat.mul_div_mul_left _ _ (by norm_num : 0 < 12)]
