module

public import UniformGap

/-!
# Large-divisor successor rows, large odd-divisor rows, and half prime-power rows at index 5

Version 0.7.0.  Every earlier file and every earlier theorem is unchanged.  This module adds nine compared
theorems.

Write `C(n, k)` for `n.choose k` and `g(n, i, j)` for `gcd (C(n, i)) (C(n, j))`.  Call `(n, i, j)` a
*counterexample* if no prime `≥ i` divides `g(n, i, j)`; the usable form of a law about counterexamples is always
the contrapositive.  No counterexample is known at any index.

## A Lucas witness at the index itself (one theorem)

* `Farm699.lucas_witness_self` : if the index `i` is prime, `n % i ^ 2 < i` and `n % i < j % i`, then `i` divides
  `g(n, i, j)`.  (`Farm699.lucas_witness` needs a prime above the index; this is the case of the index itself, where
  Lucas' theorem reads `C(n, i) ≡ n / i [MOD i]`.)

## Large-divisor successor rows: a full-row family for every index (one theorem)

* `Farm699.large_divisor_successor_row` : if `n = C * u`, every prime factor of `u` and of `v` exceeds `i`, `u ∣ n`,
  `v ∣ n - 1`, `2 ≤ i < j ≤ n / 2` and `C ^ 2 + 4 ≤ 4 * v`, then a prime `≥ i` divides `g(n, i, j)`.

The shifted gap law gives `u ∣ j` and `v ∣ j * (j - 1)`.  With `j = u * j1` and `n = C * u` one has
`v ∣ j * (n - j) = u ^ 2 * (j1 * (C - j1))`, and since `v` is coprime to `u`, `v ∣ j1 * (C - j1)`.  But
`j1 ≤ C / 2`, so `0 < j1 * (C - j1) ≤ C ^ 2 / 4 < v - 1`: a positive multiple of `v` below `v`.

## Large odd-divisor rows at index 3 (two theorems)

* `Farm699.large_odd_divisor_row`         : `n = C * u`, `4 ∣ C`, `u` odd, `3 ∤ u` or `3 ∣ C`, and
  `3 * (C - 2) * (C ^ 2 - 4) < (n - 1) * (n / 2 - 1)`: a prime `≥ 3` divides `g(n, 3, j)` for every `4 ≤ j ≤ n / 2`;
* `Farm699.large_odd_divisor_row_of_bound`: the same with the bound `8 * C + 24 ≤ u ^ 2` in place of the inequality.

Two forms of the third hypothesis are equivalent when `u ∣ n` and `4 ∣ C`: `3 ∤ u` or `3 ∣ C` says that the odd part
`c * u` of `n` is `3`-free or carries the factor `3` next to `u`, so that in both cases `u` divides the gap.

This generalises `even_multiple_prime_power_row` of version 0.6.0 from prime powers `u = p ^ e` with `4 * C ≤ p ^ e`
to every odd `u` with `u ^ 2 ≥ 8 * C + 24`.  On a counterexample the odd-part law gives `u ∣ d` for the gap
`d = n - 2 * j`, so `d = u * d1` with `d1` even, `2 ≤ d1 ≤ C - 2`.  The `±1` law gives `n - 1 ∣ 3 * (d1 ^ 2 - C ^ 2)`
(as in version 0.6.0) and the half law, with the odd part `n / 2 - 1` of `n - 2`, gives `n / 2 - 1 ∣ 3 * d1 * (d1 ^ 2 - C ^ 2)`.
The two moduli are coprime, so their product divides `3 * d1 * (d1 ^ 2 - C ^ 2)`, a nonzero number of absolute value at
most `3 * (C - 2) * (C ^ 2 - 4)`.  (In version 0.6.0 the first modulus alone had to exceed that bound, which asked for
`u ≥ 4 * C`; the second modulus has size `n / 2`, so `u ^ 2 ≥ 8 * C` suffices.)

## Half prime-power rows at index 5 (two theorems)

* `Farm699.i5_half_prime_power_row` : `n = 2 * p ^ e + t` with `p` a prime `≥ 7`, `e ≥ 1` and `t < 2`: a prime `≥ 5`
  divides `g(n, 5, j)` for every `6 ≤ j ≤ n / 2`;
* `Farm699.i5_half_power_midpoint`  : `n = 2 * p ^ e + t` with `p` a prime `≥ 7`, `e ≥ 1` and `t < 4`: a prime `≥ 5`
  divides `g(n, 5, p ^ e)`.

Write `x = p ^ e`.  The shifted law with `m = x` gives `x ∣ j.descFactorial (t + 1)`, hence `j = x + s` with `2 * s ≤ t`;
for `t < 2` this is `j = x`.  These are the pairs on which the prime `p` itself fails (its last base-`p` digit is `s ≤ t`).
They are settled by Lucas' theorem with a prime `q ≥ 7` dividing one of `2x - 3`, `2x + 1`, `2x - 1`, `x + 1`, `2x + 3`,
whose existence rests on: an odd number `≡ 3 [MOD 4]` that is `3`- and `5`-smooth is divisible by `3`; two powers of `5`
differ by `2` or `4` only in the trivial cases; and `2 ^ (a + 1) - 1` is `7 [MOD 8]` while a power of `3` is `1` or `3`.

The rows `t = 2, 3, 4` are **not** full rows by this method: for `t = 2` the pair `j = x + 1` needs a prime `≥ 7` in
`2x + 1` or in `2x - 1`, and at `x = 13` both are smooth (`27 = 3 ^ 3`, `25 = 5 ^ 2`); the pair `(28, 5, 14)` is settled
by the prime `5` itself (`gcd = 2 ^ 3 * 3 ^ 3 * 5`).  Excluding all such `x` would require solving `3 ^ a - 5 ^ c = 2`.

## The covered pairs (three theorems)

* `Farm699.covered_r7`    : `CoveredR6 n j`, `LargeOddDivisorRow n` or `LargeDivisorSuccessorRow 3 n`: a prime `≥ 3`
  divides `g(n, 3, j)` for `3 < j ≤ n / 2`;
* `Farm699.covered_i4_r7` : `CoveredI4R6 n j` or `LargeDivisorSuccessorRow 4 n`: a prime `≥ 4` divides `g(n, 4, j)`;
* `Farm699.covered_i5_r7` : `CoveredU n 5 j`, `LargeDivisorSuccessorRow 5 n` or `HalfPrimePowerRowI5 n`: a prime `≥ 5`
  divides `g(n, 5, j)`.

The case `i = 3` of the conjecture and the full conjecture `Original` remain open.
-/

@[expose] public section

namespace Farm699

/-! ## A Lucas witness at the index itself -/

/-- **Lucas witness at the prime index.** If the index `i` is prime, `n % i ^ 2 < i` (the last two base-`i` digits of
`n` are `0` and `n % i`), and `n % i < j % i`, then `i` divides both `n.choose i` and `n.choose j`. -/
theorem lucas_witness_self_thm (n i j : ℕ) (hi : i.Prime) (hn : n % i ^ 2 < i) (hj : n % i < j % i) :
    ∃ q : ℕ, q.Prime ∧ i ≤ q ∧ q ∣ Nat.gcd (n.choose i) (n.choose j) := by
  have fact : Fact i.Prime := ⟨hi⟩
  have i0 : 0 < i := Nat.Prime.pos hi
  have e1 : i * i * (n / (i * i)) + n % (i * i) = n := Nat.div_add_mod n (i * i)
  have e2 : i * (n / i) + n % i = n := Nat.div_add_mod n i
  have hsq : i * i = i ^ 2 := by ring
  have hlt : n % (i * i) < i := by rw [hsq]; exact hn
  have hm : n % (i * i) = n % i :=
    (Nat.mod_eq_of_lt hlt).symm.trans (Nat.mod_mod_of_dvd n (dvd_mul_right i i))
  have e1' : i * (i * (n / (i * i))) + n % (i * i) = n := by rw [← Nat.mul_assoc]; exact e1
  have hkey : i * (i * (n / (i * i))) = i * (n / i) := by
    have h : i * (i * (n / (i * i))) + n % (i * i) = i * (n / i) + n % i := e1'.trans e2.symm
    rw [hm] at h
    exact Nat.add_right_cancel h
  have hni : i ∣ n / i := ⟨n / (i * i), (Nat.eq_of_mul_eq_mul_left i0 hkey).symm⟩
  have h1 : n.choose i ≡ 0 [MOD i] := by
    calc n.choose i ≡ (n % i).choose (i % i) * (n / i).choose (i / i) [MOD i] :=
        Choose.choose_modEq_choose_mod_mul_choose_div_nat
      _ ≡ 1 * (n / i) [MOD i] := by
          rw [Nat.mod_self, Nat.div_self i0, Nat.choose_zero_right, Nat.choose_one_right]
      _ ≡ 1 * 0 [MOD i] := Nat.ModEq.mul (show (1 : ℕ) ≡ 1 [MOD i] from rfl) (Nat.modEq_zero_iff_dvd.mpr hni)
      _ ≡ 0 [MOD i] := rfl
  have h2 : n.choose j ≡ 0 [MOD i] := by
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := j) (p := i)
    rw [Nat.choose_eq_zero_of_lt hj] at h
    simpa using h
  exact ⟨i, hi, Nat.le_refl i, Nat.dvd_gcd (Nat.modEq_zero_iff_dvd.mp h1) (Nat.modEq_zero_iff_dvd.mp h2)⟩

/-! ## Large-divisor successor rows -/

/-- **Large-divisor successor rows.** If `2 ≤ i < j ≤ n / 2`, `n = C * u`, every prime factor of `u` exceeds `i`,
`v ∣ n - 1` with every prime factor of `v` exceeding `i`, and `C ^ 2 + 4 ≤ 4 * v`, then a prime `≥ i` divides
`gcd (n.choose i) (n.choose j)`. -/
theorem large_divisor_successor_row_thm (n i j u v C : ℕ) (hi : 2 ≤ i) (hij : i < j) (h2 : j ≤ n / 2)
    (hn : n = C * u) (hpr : ∀ q, q.Prime → q ∣ u → i < q)
    (hv : v ∣ n - 1) (hprv : ∀ q, q.Prime → q ∣ v → i < q) (hs : C ^ 2 + 4 ≤ 4 * v) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra bad
  have hu : u ∣ n := ⟨C, by rw [hn, mul_comm]⟩
  have h0 : u ∣ j := by
    have h := uniform_shift_gap_law_thm n i j 0 u (by omega) (by omega) (by simpa using hu) hpr bad
    simpa [Nat.descFactorial_one] using h
  obtain ⟨j1, hj1⟩ := h0
  have hj1pos : 0 < j1 := by
    rcases Nat.eq_zero_or_pos j1 with h | h
    · rw [h, mul_zero] at hj1; omega
    · exact h
  have hupos : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, mul_zero] at hn; omega
    · exact h
  have h1 : v ∣ j.descFactorial 2 :=
    uniform_shift_gap_law_thm n i j 1 v (by omega) (by omega) hv hprv bad
  rw [desc_two] at h1
  have h1' : v ∣ j * (j - 1) := by simpa [mul_comm] using h1
  have hle : 2 * j1 ≤ C := by
    have hb : 2 * (n / 2) ≤ n := by have := Nat.div_add_mod n 2; omega
    have ha : u * (2 * j1) ≤ u * C := by
      calc u * (2 * j1) = 2 * j := by rw [hj1]; ring
        _ ≤ 2 * (n / 2) := Nat.mul_le_mul_left 2 h2
        _ ≤ n := hb
        _ = u * C := by rw [hn]; ring
    exact Nat.le_of_mul_le_mul_left ha hupos
  obtain ⟨D, hD⟩ : ∃ D, C = j1 + D := ⟨C - j1, by omega⟩
  have hdj : j1 ≤ D := by omega
  have hDpos : 0 < D := by omega
  have hcuv : Nat.Coprime v u := by
    apply Nat.coprime_of_dvd
    intro q hq hqv hqu
    have hq1 : q ∣ n := hqu.trans hu
    have hq2 : q ∣ n - 1 := hqv.trans hv
    have hq3 : q ∣ n - (n - 1) := Nat.dvd_sub hq1 hq2
    have hq4 : n - (n - 1) = 1 := by omega
    rw [hq4] at hq3
    exact hq.ne_one (Nat.dvd_one.mp hq3)
  have hsub : C * u - u * j1 = u * D := by
    have h := Nat.sub_mul C j1 u
    rw [show C - j1 = D by omega] at h
    calc C * u - u * j1 = C * u - j1 * u := by ring
      _ = D * u := h.symm
      _ = u * D := by ring
  have e : u * (u * (j1 * D)) = j * (n - j) := by rw [hj1, hn, hsub]; ring
  have hdvd : v ∣ j * (n - j) := by
    have hnj : n - j = (n - 1) - (j - 1) := by omega
    rw [hnj, Nat.mul_sub]
    refine Nat.dvd_sub ?_ h1'
    exact dvd_trans hv (dvd_mul_of_dvd_right (dvd_refl (n - 1)) j)
  rw [← e] at hdvd
  have hstep1 : v ∣ u * (j1 * D) := (hcuv.dvd_mul_left).mp hdvd
  have hvjD : v ∣ j1 * D := (hcuv.dvd_mul_left).mp hstep1
  obtain ⟨E, hE⟩ : ∃ E, D = j1 + E := ⟨D - j1, by omega⟩
  have hsq : C * C = E * E + 4 * (j1 * D) := by rw [hD, hE]; ring
  have h4 : 4 * (j1 * D) ≤ C ^ 2 := by
    rw [pow_two, hsq]; exact Nat.le_add_left _ _
  have hlt : j1 * D < v := by
    have h5 : 4 * (j1 * D) + 4 ≤ 4 * v := by omega
    omega
  have hjDpos : 0 < j1 * D := Nat.mul_pos hj1pos hDpos
  have := Nat.eq_zero_of_dvd_of_lt hvjD hlt
  omega

/-! ## Large odd-divisor rows at index 3 -/

/-- **Large odd-divisor rows at index 3.** If `n = C * u` with `4 ∣ C`, `u` odd, `3 ∤ u` or `3 ∣ C`, and
`3 * (C - 2) * (C ^ 2 - 4) < (n - 1) * (n / 2 - 1)`, then a prime `≥ 3` divides `gcd (n.choose 3) (n.choose j)` for
every `4 ≤ j ≤ n / 2`. -/
theorem large_odd_divisor_row_thm (n j C u : ℕ) (hn : n = C * u) (hC : 4 ∣ C) (hodd : Odd u)
    (h3 : ¬ 3 ∣ u ∨ 3 ∣ C)
    (hs : 3 * (C - 2) * (C ^ 2 - 4) < (n - 1) * (n / 2 - 1))
    (hj : 4 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  by_contra bad
  obtain ⟨r, hr⟩ := hodd
  have hupos : 0 < u := by omega
  have hC0 : 0 < C := by
    by_contra h
    have h0 : C = 0 := by omega
    rw [h0, zero_mul] at hn
    omega
  have hC4 : 4 ≤ C := Nat.le_of_dvd hC0 hC
  have hC2 : 2 ∣ C := dvd_trans (by decide : 2 ∣ 4) hC
  have hev : 2 ∣ n := by rw [hn]; exact dvd_trans hC2 (dvd_mul_right C u)
  have hn8 : 8 ≤ n := by omega
  obtain ⟨d, hd⟩ : ∃ d, n = 2 * j + d := ⟨n - 2 * j, by omega⟩
  obtain ⟨hd2, hg⟩ := even_gap_law_thm n j d hn8 (by omega) hev hd bad
  obtain ⟨k, c, hcodd, hCk⟩ := exists_two_pow_mul_odd C hC0
  have hw : c * u * 2 ^ k = n := by rw [hn, hCk]; ring
  have hh := odd_part_gap_law_thm n j d (c * u) k (by omega) hd hw (hcodd.mul ⟨r, hr⟩) bad
  have hud : u ∣ d := by
    have h1 : u ∣ 3 * d := dvd_trans (dvd_mul_left u c) hh
    rcases h3 with h3n | h3d
    · have hc3 : Nat.Coprime u 3 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3n).symm
      exact hc3.dvd_mul_left.mp h1
    · have h3c : 3 ∣ c := by
        rw [hCk] at h3d
        have hc32 : Nat.Coprime 3 (2 ^ k) :=
          Nat.Coprime.pow_right k ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by decide))
        exact hc32.dvd_mul_left.mp h3d
      obtain ⟨c', hc'⟩ := h3c
      obtain ⟨k', hk'⟩ := hh
      rw [hc'] at hk'
      have hdk : 3 * d = 3 * (c' * u * k') := by rw [hk']; ring
      have hk0 : d = c' * u * k' := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 3) hdk
      exact ⟨c' * k', hk0.trans (by rw [mul_assoc]; exact Nat.mul_left_comm c' u k')⟩
  obtain ⟨d1, hd1⟩ := hud
  have hde : 2 ∣ d := by obtain ⟨s, hs⟩ := hev; omega
  have hd1e : 2 ∣ d1 := by
    rw [hd1] at hde
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp hde with h | h
    · obtain ⟨s, hs⟩ := (⟨r, hr⟩ : ∃ s, u = 2 * s + 1); omega
    · exact h
  have hd1ge2 : 2 ≤ d1 := by
    rcases Nat.eq_zero_or_pos d1 with h0 | h0
    · rw [h0, mul_zero] at hd1; omega
    · omega
  have hn' : n = u * C := by rw [hn, mul_comm]
  have hd1lt : d1 < C := by
    apply Nat.lt_of_mul_lt_mul_left
    show u * d1 < u * C
    have hle : u * d1 + 8 ≤ n := by omega
    omega
  have hd1le : d1 + 2 ≤ C := by omega
  -- n / 2 = 2 * (c4 * u), so n / 2 - 1 = 2 * (c4 * u) - 1 is odd
  obtain ⟨c4, hc4⟩ := id hC
  have hc4pos : 0 < c4 := by omega
  obtain ⟨v, hv⟩ : ∃ v, c4 * u = v := ⟨_, rfl⟩
  have hn2 : n / 2 = 2 * v := by
    calc n / 2 = 4 * c4 * u / 2 := by rw [hn, hc4]
      _ = 2 * (2 * c4 * u) / 2 := by congr 1; ring
      _ = 2 * c4 * u := Nat.mul_div_cancel_left _ (by decide)
      _ = 2 * v := by rw [← hv]; ring
  have hMdef : n / 2 - 1 = 2 * v - 1 := by rw [hn2]
  have hvpos : 0 < v := by rw [← hv]; exact Nat.mul_pos hc4pos hupos

  have hModd : Odd (n / 2 - 1) := ⟨v - 1, by rw [hMdef]; omega⟩
  have hM2 : (n / 2 - 1) * 2 ^ 1 = n - 2 := by
    rw [pow_one]
    have hnd : 2 * (n / 2) = n := Nat.mul_div_cancel' hev
    rw [Nat.sub_mul]
    omega
  have hhalf := half_gap_law_thm n j d (n / 2 - 1) 1 (by omega) hd hM2 hModd bad
  have hcopMu : Nat.Coprime (n / 2 - 1) u := by
    apply Nat.coprime_of_dvd
    intro q hq hqM hqu
    have hqv : q ∣ v := by rw [← hv]; exact dvd_mul_of_dvd_right hqu c4
    have h1 : q ∣ 2 * v := dvd_mul_of_dvd_right hqv 2
    have h2 : q ∣ 2 * v - (n / 2 - 1) := Nat.dvd_sub h1 hqM
    have h3 : 2 * v - (n / 2 - 1) = 1 := by omega
    rw [h3] at h2
    exact hq.ne_one (Nat.dvd_one.mp h2)
  -- the ±1 law over the integers
  have hgZ : ((n - 1 : ℕ) : ℤ) ∣ ((3 * (d - 1) * (d + 1) : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hg
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_sub (by omega : 1 ≤ d),
    Int.natCast_sub (by omega : 1 ≤ n)] at hgZ
  push_cast at hgZ
  obtain ⟨k1, hk1⟩ := hgZ
  have hCd : ((C : ℕ) : ℤ) * ((d : ℕ) : ℤ) = ((n : ℕ) : ℤ) * ((d1 : ℕ) : ℤ) := by
    have h1 : ((d : ℕ) : ℤ) = ((u : ℕ) : ℤ) * ((d1 : ℕ) : ℤ) := by exact_mod_cast hd1
    have h2 : ((n : ℕ) : ℤ) = ((C : ℕ) : ℤ) * ((u : ℕ) : ℤ) := by exact_mod_cast hn
    rw [h1, h2]; ring
  have hA : ((n : ℕ) : ℤ) - 1 ∣ (3 : ℤ) * ((((n : ℕ) : ℤ) * ((d1 : ℕ) : ℤ)) ^ 2 - ((C : ℕ) : ℤ) ^ 2) := by
    refine ⟨((C : ℕ) : ℤ) ^ 2 * k1, ?_⟩
    rw [← hCd]
    linear_combination ((C : ℕ) : ℤ) ^ 2 * hk1
  have hB : ((n : ℕ) : ℤ) - 1 ∣ (3 : ℤ) * ((((n : ℕ) : ℤ) * ((d1 : ℕ) : ℤ)) ^ 2 - ((d1 : ℕ) : ℤ) ^ 2) := by
    refine ⟨(3 : ℤ) * (((n : ℕ) : ℤ) + 1) * ((d1 : ℕ) : ℤ) ^ 2, ?_⟩
    ring
  obtain ⟨k', hk'⟩ := Int.dvd_sub hA hB
  have hk'' : (((n : ℕ) : ℤ) - 1) * k' = (3 : ℤ) * (((d1 : ℕ) : ℤ) ^ 2 - ((C : ℕ) : ℤ) ^ 2) := by
    rw [← hk']; ring
  -- the half law over the integers
  have hhZ : ((n / 2 - 1 : ℕ) : ℤ) ∣ ((3 * d * (d - 2) * (d + 2) : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr hhalf
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_sub (by omega : 2 ≤ d)] at hhZ
  push_cast at hhZ
  obtain ⟨k2, hk2⟩ := hhZ
  have hdZ : ((d : ℕ) : ℤ) = ((u : ℕ) : ℤ) * ((d1 : ℕ) : ℤ) := by exact_mod_cast hd1
  rw [hdZ] at hk2
  have hk2' : ((n / 2 - 1 : ℕ) : ℤ) * k2 =
      (3 : ℤ) * ((u : ℕ) : ℤ) * ((d1 : ℕ) : ℤ) * (((u : ℕ) : ℤ) ^ 2 * ((d1 : ℕ) : ℤ) ^ 2 - 4) := by
    rw [← hk2]; ring
  have hNC : ((n : ℕ) : ℤ) = ((C : ℕ) : ℤ) * ((u : ℕ) : ℤ) := by exact_mod_cast hn
  have hnm : ((n : ℕ) : ℤ) = 2 * (((n / 2 - 1 : ℕ) : ℤ) + 1) := by
    have h1 : ((n / 2 - 1 : ℕ) : ℤ) + 1 = ((n / 2 : ℕ) : ℤ) := by
      have h2 : 1 ≤ n / 2 := by omega
      rw [Int.natCast_sub h2]
      push_cast
      omega
    have hnd : ((n : ℕ) : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' hev).symm
    calc ((n : ℕ) : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) := hnd
      _ = 2 * (((n / 2 - 1 : ℕ) : ℤ) + 1) := by rw [h1]
  have hNC2 : (((C : ℕ) : ℤ) * ((u : ℕ) : ℤ)) ^ 2 = (4 : ℤ) * (((n / 2 - 1 : ℕ) : ℤ) + 1) ^ 2 := by
    rw [← hNC, hnm]; ring
  have e4 : ((n / 2 - 1 : ℕ) : ℤ) * (((C : ℕ) : ℤ) ^ 2 * k2) =
      (3 : ℤ) * ((u : ℕ) : ℤ) * ((d1 : ℕ) : ℤ) *
        (4 * (((n / 2 - 1 : ℕ) : ℤ) * (((n / 2 - 1 : ℕ) : ℤ) + 2) * ((d1 : ℕ) : ℤ) ^ 2 +
          (((d1 : ℕ) : ℤ) ^ 2 - ((C : ℕ) : ℤ) ^ 2))) := by
    linear_combination ((C : ℕ) : ℤ) ^ 2 * hk2' +
      (3 * ((u : ℕ) : ℤ) * ((d1 : ℕ) : ℤ) * ((d1 : ℕ) : ℤ) ^ 2) * hNC2
  have e5 : ((n / 2 - 1 : ℕ) : ℤ) * (((C : ℕ) : ℤ) ^ 2 * k2 -
      12 * ((u : ℕ) : ℤ) * ((d1 : ℕ) : ℤ) ^ 3 * (((n / 2 - 1 : ℕ) : ℤ) + 2)) =
      (4 : ℤ) * ((u : ℕ) : ℤ) * (((d1 : ℕ) : ℤ) * (3 * (((d1 : ℕ) : ℤ) ^ 2 - ((C : ℕ) : ℤ) ^ 2))) := by
    linear_combination e4
  have hc2 : Nat.Coprime (n / 2 - 1) 2 := by
    apply Nat.coprime_of_dvd
    intro q hq hqM hq2
    have hq2' : q = 2 := ((Nat.dvd_prime Nat.prime_two).mp hq2).resolve_left hq.ne_one
    obtain ⟨t, ht⟩ := hModd
    rw [hq2'] at hqM
    omega
  have hcopMu4 : Nat.Coprime (n / 2 - 1) (2 * (2 * u)) := hc2.mul_right (hc2.mul_right hcopMu)
  have hcast : ((2 * (2 * u) : ℕ) : ℤ) = 4 * ((u : ℕ) : ℤ) := by push_cast; ring
  have hM' : ((n / 2 - 1 : ℕ) : ℤ) ∣ (((d1 : ℕ) : ℤ) * (3 * (((d1 : ℕ) : ℤ) ^ 2 -
      ((C : ℕ) : ℤ) ^ 2))) * ((2 * (2 * u) : ℕ) : ℤ) :=
    ⟨_, by rw [hcast, mul_comm]; exact e5.symm⟩
  have hMd : ((n / 2 - 1 : ℕ) : ℤ) ∣ ((d1 : ℕ) : ℤ) * (3 * (((d1 : ℕ) : ℤ) ^ 2 - ((C : ℕ) : ℤ) ^ 2)) :=
    (Nat.isCoprime_iff_coprime.mpr hcopMu4).dvd_of_dvd_mul_right hM'
  have hNE : ((n : ℕ) : ℤ) - 1 ∣ ((d1 : ℕ) : ℤ) * (3 * (((d1 : ℕ) : ℤ) ^ 2 - ((C : ℕ) : ℤ) ^ 2)) := by
    refine ⟨((d1 : ℕ) : ℤ) * k', ?_⟩
    linear_combination (-((d1 : ℕ) : ℤ)) * hk''
  have hcopNM : Nat.Coprime (n - 1) (n / 2 - 1) := by
    apply Nat.coprime_of_dvd
    intro q hq hq1 hq2
    have h1 : q ∣ (n - 1) - 2 * (n / 2 - 1) := Nat.dvd_sub hq1 (dvd_mul_of_dvd_right hq2 2)
    have h2 : (n - 1) - 2 * (n / 2 - 1) = 1 := by
      have := Nat.mul_div_cancel' hev; omega
    rw [h2] at h1
    exact hq.ne_one (Nat.dvd_one.mp h1)
  have hcop' := Nat.isCoprime_iff_coprime.mpr hcopNM
  rw [Int.natCast_sub (by omega : 1 ≤ n)] at hcop'
  have hprod0 := hcop'.mul_dvd hNE hMd
  obtain ⟨k'', hk''⟩ := hprod0
  norm_num at hk''
  have hk3 : (((n : ℕ) : ℤ) - 1) * ((n / 2 - 1 : ℕ) : ℤ) * k'' =
      (3 : ℤ) * ((d1 : ℕ) : ℤ) * (((d1 : ℕ) : ℤ) ^ 2 - ((C : ℕ) : ℤ) ^ 2) := by
    rw [← hk'']; ring
  clear hh hw hg hk1 hCd hA hB hk' hk'' hk2 hk2' hdZ hNC hnm hNC2 e4 e5 hcast hM' hMd hNE hcopNM
    hcop' hM2 hCk hC2 hcodd
  -- the size bounds
  have hDZ2 : (2 : ℤ) ≤ ((d1 : ℕ) : ℤ) := by exact_mod_cast hd1ge2
  have hDZle : ((d1 : ℕ) : ℤ) + 2 ≤ ((C : ℕ) : ℤ) := by exact_mod_cast hd1le
  have hltN : ((d1 : ℕ) : ℤ) ^ 2 < ((C : ℕ) : ℤ) ^ 2 := by
    have h := Nat.pow_lt_pow_left hd1lt (by decide : (2 : ℕ) ≠ 0)
    exact_mod_cast h
  have hC4sq : 16 ≤ C ^ 2 := Nat.pow_le_pow_left hC4 2
  have hCsq : (16 : ℤ) ≤ ((C : ℕ) : ℤ) ^ 2 := by exact_mod_cast hC4sq
  have hDsq : (4 : ℤ) ≤ ((d1 : ℕ) : ℤ) ^ 2 := by
    have h := Nat.pow_le_pow_left hd1ge2 2
    norm_num at h
    exact_mod_cast h
  have hneg : (3 : ℤ) * ((d1 : ℕ) : ℤ) * (((d1 : ℕ) : ℤ) ^ 2 - ((C : ℕ) : ℤ) ^ 2) < 0 := by
    have h1 : 0 < (3 : ℤ) * ((d1 : ℕ) : ℤ) := by positivity
    have h2 : ((d1 : ℕ) : ℤ) ^ 2 - ((C : ℕ) : ℤ) ^ 2 < 0 := by linarith
    exact mul_neg_of_pos_of_neg h1 h2
  have hmul : ((d1 : ℕ) : ℤ) * (((C : ℕ) : ℤ) ^ 2 - ((d1 : ℕ) : ℤ) ^ 2) ≤
      (((C : ℕ) : ℤ) - 2) * (((C : ℕ) : ℤ) ^ 2 - 4) := by
    refine mul_le_mul (by linarith) ?_ (by linarith) (by linarith)
    linarith
  have hZabs : |(3 : ℤ) * ((d1 : ℕ) : ℤ) * (((d1 : ℕ) : ℤ) ^ 2 - ((C : ℕ) : ℤ) ^ 2)| ≤
      (3 : ℤ) * (((C : ℕ) : ℤ) - 2) * (((C : ℕ) : ℤ) ^ 2 - 4) := by
    rw [abs_of_neg hneg]
    calc -(3 * ((d1 : ℕ) : ℤ) * (((d1 : ℕ) : ℤ) ^ 2 - ((C : ℕ) : ℤ) ^ 2)) =
        3 * (((d1 : ℕ) : ℤ) * (((C : ℕ) : ℤ) ^ 2 - ((d1 : ℕ) : ℤ) ^ 2)) := by ring
      _ ≤ (3 : ℤ) * (((C : ℕ) : ℤ) - 2) * (((C : ℕ) : ℤ) ^ 2 - 4) := by
        linarith [mul_le_mul_of_nonneg_left hmul (show (0 : ℤ) ≤ 3 by norm_num)]
  have hsZ : ((3 * (C - 2) * (C ^ 2 - 4) : ℕ) : ℤ) < (((n - 1) * (n / 2 - 1) : ℕ) : ℤ) := Nat.cast_lt.mpr hs
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_sub (show 2 ≤ C by omega),
    Int.natCast_sub (show 4 ≤ C ^ 2 by omega), Int.natCast_sub (show 1 ≤ n by omega)] at hsZ
  push_cast at hsZ
  have hMZ : 0 < ((n / 2 - 1 : ℕ) : ℤ) := by exact_mod_cast (show 0 < n / 2 - 1 by omega)
  have hNZ : 0 < ((n : ℕ) : ℤ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  exact dvd_abs_bound ((((n : ℕ) : ℤ) - 1) * ((n / 2 - 1 : ℕ) : ℤ)) _ k''
    (3 * (((C : ℕ) : ℤ) - 2) * (((C : ℕ) : ℤ) ^ 2 - 4)) (mul_pos hNZ hMZ) hk3 (ne_of_lt hneg) hZabs hsZ

/-- **Large odd-divisor rows at index 3, with the bound.** If `n = C * u` with `4 ∣ C`, `u` odd, `3 ∤ u` or `3 ∣ C`,
and `8 * C + 24 ≤ u ^ 2`, then a prime `≥ 3` divides `gcd (n.choose 3) (n.choose j)` for every `4 ≤ j ≤ n / 2`. -/
theorem large_odd_divisor_row_of_bound_thm (n j C u : ℕ) (hn : n = C * u) (hC : 4 ∣ C) (hodd : Odd u)
    (h3 : ¬ 3 ∣ u ∨ 3 ∣ C) (hb : 8 * C + 24 ≤ u ^ 2) (hj : 4 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  obtain ⟨c, hc⟩ := id hC
  have hcpos : 0 < c := by
    by_contra h
    have h0 : c = 0 := by omega
    rw [h0] at hc
    have hC0' : C = 0 := by omega
    rw [hC0', zero_mul] at hn
    omega
  have hC4 : 4 ≤ C := by rw [hc]; omega
  have hb' : 32 * c + 24 ≤ u ^ 2 := by rw [hc] at hb; omega
  have hu8 : 8 ≤ u := by
    by_contra h
    have h7 : u ≤ 7 := by omega
    have hle : u ^ 2 ≤ 7 ^ 2 := Nat.pow_le_pow_left h7 2
    norm_num at hle
    have h56 : 56 ≤ 8 * C + 24 := by omega
    have h2 : 56 ≤ u ^ 2 := le_trans h56 hb
    exact absurd (le_trans h2 hle) (by decide)
  have hu9 : 9 ≤ u := by obtain ⟨r, hr⟩ := hodd; omega
  have hn2 : n / 2 = 2 * c * u := by
    calc n / 2 = 4 * c * u / 2 := by rw [hn, hc]
      _ = 2 * (2 * c * u) / 2 := by congr 1; ring
      _ = 2 * c * u := Nat.mul_div_cancel_left _ (by decide)
  have hcu : 9 ≤ c * u := by
    calc 9 = 9 * 1 := by ring
      _ ≤ 9 * c := Nat.mul_le_mul_left 9 hcpos
      _ = c * 9 := by ring
      _ ≤ c * u := Nat.mul_le_mul_left c hu9
  -- the inequality, over the integers
  have h1 : (32 : ℤ) * c + 24 ≤ ((u : ℕ) : ℤ) ^ 2 := by exact_mod_cast hb'
  have hA : (0 : ℤ) ≤ 8 * ((c : ℕ) : ℤ) ^ 2 * (((u : ℕ) : ℤ) ^ 2 - (32 * c + 24)) :=
    mul_nonneg (by positivity) (by linarith)
  have hB : (0 : ℤ) ≤ ((c : ℕ) : ℤ) * ((u : ℕ) : ℤ) * (((c : ℕ) : ℤ) * ((u : ℕ) : ℤ) - 9) := by
    refine mul_nonneg (by positivity) ?_
    have h : ((9 : ℕ) : ℤ) ≤ ((c * u : ℕ) : ℤ) := Nat.cast_le.mpr hcu
    rw [Nat.cast_mul] at h
    linarith
  have hc1 : (1 : ℤ) ≤ c := by exact_mod_cast hcpos
  have hD : (0 : ℤ) ≤ (((c : ℕ) : ℤ) - 1) * ((c : ℕ) : ℤ) ^ 2 := mul_nonneg (by linarith) (by positivity)
  have key : (3 : ℤ) * (((C : ℕ) : ℤ) - 2) * (((C : ℕ) : ℤ) ^ 2 - 4) <
      (((n : ℕ) : ℤ) - 1) * (((n / 2 : ℕ) : ℤ) - 1) := by
    rw [hn2, hn, hc]
    push_cast
    nlinarith [hA, hB, hD]
  apply large_odd_divisor_row_thm n j C u hn hC hodd h3 ?_ hj h2
  have hC4' : 16 ≤ C ^ 2 := Nat.pow_le_pow_left hC4 2
  have key' : ((3 * (C - 2) * (C ^ 2 - 4) : ℕ) : ℤ) < (((n - 1) * (n / 2 - 1) : ℕ) : ℤ) := by
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_sub (show 2 ≤ C by omega),
      Int.natCast_sub (show 4 ≤ C ^ 2 by omega), Int.natCast_sub (show 1 ≤ n by omega),
      Int.natCast_sub (show 1 ≤ n / 2 by omega), Int.natCast_pow]
    push_cast
    exact key
  exact_mod_cast key'

/-! ## Auxiliary arithmetic for the index-5 rows -/

/-- An odd number that is not divisible by `3` and has no prime factor `≥ 7` is a power of `5`. -/
theorem pow_five_of_odd_not_three {N : ℕ} (hN : Odd N) (hno3 : ¬ 3 ∣ N) (h : ∀ q, q.Prime → q ∣ N → ¬ 7 ≤ q) :
    ∃ b, N = 5 ^ b := by
  refine eq_pow_of_primes_eq (r := 5) (by decide) ?_
  intro q hq hqd
  rcases Nat.Prime.eq_two_or_odd' hq with h2 | ho
  · exfalso; obtain ⟨s, hs⟩ := hN; rw [h2] at hqd; omega
  · obtain ⟨s, hs⟩ := ho
    have h1 : q ≠ 1 := hq.ne_one
    have h3' : q ≠ 3 := by intro h3'; rw [h3'] at hqd; exact hno3 hqd
    have h7 : ¬ 7 ≤ q := h q hq hqd
    have hq5 : q = 5 := by omega
    exact hq5

/-- An odd number that is not divisible by `5` and has no prime factor `≥ 7` is a power of `3`. -/
theorem pow_three_of_odd_not_five {N : ℕ} (hN : Odd N) (hno5 : ¬ 5 ∣ N) (h : ∀ q, q.Prime → q ∣ N → ¬ 7 ≤ q) :
    ∃ b, N = 3 ^ b := by
  refine eq_pow_of_primes_eq (r := 3) (by decide) ?_
  intro q hq hqd
  rcases Nat.Prime.eq_two_or_odd' hq with h2 | ho
  · exfalso; obtain ⟨s, hs⟩ := hN; rw [h2] at hqd; omega
  · obtain ⟨s, hs⟩ := ho
    have h1 : q ≠ 1 := hq.ne_one
    have h5' : q ≠ 5 := by intro h5'; rw [h5'] at hqd; exact hno5 hqd
    have h7 : ¬ 7 ≤ q := h q hq hqd
    have hq3 : q = 3 := by omega
    exact hq3

/-- A number that is divisible neither by `3` nor by `5` and has no prime factor `≥ 7` is a power of `2`. -/
theorem pow_two_of_not_three_five {N : ℕ} (hno3 : ¬ 3 ∣ N) (hno5 : ¬ 5 ∣ N)
    (h : ∀ q, q.Prime → q ∣ N → ¬ 7 ≤ q) : ∃ a, N = 2 ^ a := by
  refine eq_pow_of_primes_eq (r := 2) Nat.prime_two ?_
  intro q hq hqd
  rcases Nat.Prime.eq_two_or_odd' hq with h2 | ho
  · exact h2
  · obtain ⟨s, hs⟩ := ho
    have h1 : q ≠ 1 := hq.ne_one
    have h3' : q ≠ 3 := by intro h3'; rw [h3'] at hqd; exact hno3 hqd
    have h5' : q ≠ 5 := by intro h5'; rw [h5'] at hqd; exact hno5 hqd
    exact absurd (h q hq hqd) (by omega)

theorem pow_five_dvd {b : ℕ} (hb : 0 < b) : 5 ∣ 5 ^ b :=
  ⟨5 ^ (b - 1), by rw [← pow_succ']; congr 1; omega⟩

theorem three_pow_mod_three {b : ℕ} (hb : 0 < b) : 3 ^ b % 3 = 0 := by
  rw [Nat.pow_mod, Nat.mod_self, Nat.zero_pow hb, Nat.zero_mod]

/-- **Fact F.** For odd `x ≥ 5` with `3 ∤ x`, the number `2 * x - 3` has a prime factor `≥ 7`. -/
theorem prime_seven_two_mul_sub_three {x : ℕ} (hodd : Odd x) (h3 : ¬ 3 ∣ x) (hx : 5 ≤ x) :
    ∃ q, q.Prime ∧ 7 ≤ q ∧ q ∣ 2 * x - 3 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨r, hr⟩ := hodd
  have hNodd : Odd (2 * x - 3) := ⟨2 * r - 1, by omega⟩
  have hN3 : ¬ 3 ∣ 2 * x - 3 := by
    intro h
    have h3x : 3 ∣ x := by omega
    exact h3 h3x
  have hall : ∀ q, q.Prime → q ∣ 2 * x - 3 → ¬ 7 ≤ q := fun q hq hqd h7 => absurd hqd (hcon q hq h7)
  obtain ⟨b, hb⟩ := pow_five_of_odd_not_three hNodd hN3 hall
  have hm4 : (2 * x - 3) % 4 = 3 := by omega
  rw [hb, Nat.pow_mod] at hm4
  simp at hm4

/-- **Fact G.** For odd `x ≥ 7` with `3 ∤ x`, one of `x + 1`, `2 * x + 1`, `2 * x - 1` has a prime factor `≥ 7`. -/
theorem prime_seven_of_half_row_two {x : ℕ} (hodd : Odd x) (h3 : ¬ 3 ∣ x) (hx : 7 ≤ x) :
    ∃ q, q.Prime ∧ 7 ≤ q ∧ (q ∣ x + 1 ∨ q ∣ 2 * x + 1 ∨ q ∣ 2 * x - 1) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨r, hr⟩ := hodd
  have hallA : ∀ q, q.Prime → q ∣ x + 1 → ¬ 7 ≤ q := fun q hq hqd h7 => absurd hqd (hcon q hq h7).1
  have hallB : ∀ q, q.Prime → q ∣ 2 * x + 1 → ¬ 7 ≤ q := fun q hq hqd h7 => absurd hqd (hcon q hq h7).2.1
  have hallC : ∀ q, q.Prime → q ∣ 2 * x - 1 → ¬ 7 ≤ q := fun q hq hqd h7 => absurd hqd (hcon q hq h7).2.2
  have hoddB : Odd (2 * x + 1) := ⟨x, by omega⟩
  have hoddC : Odd (2 * x - 1) := ⟨x - 1, by omega⟩
  rcases (show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega) with hm | hm | hm
  · exact h3 (by omega)
  · -- 3 ∣ 2x + 1 and 3 ∤ 2x - 1: 2x - 1 is a power of 5
    have h3C : ¬ 3 ∣ 2 * x - 1 := by omega
    obtain ⟨c, hc⟩ := pow_five_of_odd_not_three hoddC h3C hallC
    have hcpos : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · rw [h0, pow_zero] at hc; omega
      · exact h0
    have h5c : 5 ∣ 2 * x - 1 := by rw [hc]; exact pow_five_dvd hcpos
    have hno5A : ¬ 5 ∣ x + 1 := by omega
    have hno3A : ¬ 3 ∣ x + 1 := by omega
    obtain ⟨a, ha⟩ := pow_two_of_not_three_five hno3A hno5A hallA
    have hno5B : ¬ 5 ∣ 2 * x + 1 := by omega
    obtain ⟨b, hb⟩ := pow_three_of_odd_not_five hoddB hno5B hallB
    have ha3 : 3 ≤ a := by
      have hx8 : 8 ≤ 2 ^ a := by rw [← ha]; omega
      by_contra h
      have h2 : a ≤ 2 := by omega
      interval_cases a <;> simp at hx8
    have hkey : 2 ^ (a + 1) = 3 ^ b + 1 := by rw [pow_succ, ← ha, ← hb]; ring
    have h2mod : 2 ^ (a + 1) % 8 = 0 := two_pow_mod_eight (by omega)
    have h3mod : 3 ^ b % 8 = 1 ∨ 3 ^ b % 8 = 3 := three_pow_mod_eight b
    rw [hkey] at h2mod
    omega
  · -- 3 ∣ 2x - 1 and 3 ∤ 2x + 1: 2x + 1 is a power of 5
    have h3B : ¬ 3 ∣ 2 * x + 1 := by omega
    obtain ⟨d, hd⟩ := pow_five_of_odd_not_three hoddB h3B hallB
    have hm : (2 * x + 2) % 4 = 0 := by omega
    have heq : 2 * x + 2 = 5 ^ d + 1 := by omega
    rw [heq, Nat.add_mod, Nat.pow_mod] at hm
    simp at hm

/-- **Fact K.** For odd `x ≥ 7` with `3 ∤ x`, one of `2 * x + 3`, `x + 1`, `2 * x + 1` has a prime factor `≥ 7`. -/
theorem prime_seven_of_half_row_three {x : ℕ} (hodd : Odd x) (h3 : ¬ 3 ∣ x) (hx : 7 ≤ x) :
    ∃ q, q.Prime ∧ 7 ≤ q ∧ (q ∣ 2 * x + 3 ∨ q ∣ x + 1 ∨ q ∣ 2 * x + 1) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨r, hr⟩ := hodd
  have hallA : ∀ q, q.Prime → q ∣ x + 1 → ¬ 7 ≤ q := fun q hq hqd h7 => absurd hqd (hcon q hq h7).2.1
  have hallB : ∀ q, q.Prime → q ∣ 2 * x + 1 → ¬ 7 ≤ q := fun q hq hqd h7 => absurd hqd (hcon q hq h7).2.2
  have hall0 : ∀ q, q.Prime → q ∣ 2 * x + 3 → ¬ 7 ≤ q := fun q hq hqd h7 => absurd hqd (hcon q hq h7).1
  have hodd0 : Odd (2 * x + 3) := ⟨x + 1, by omega⟩
  have hoddB : Odd (2 * x + 1) := ⟨x, by omega⟩
  have h3N0 : ¬ 3 ∣ 2 * x + 3 := by omega
  obtain ⟨c, hc⟩ := pow_five_of_odd_not_three hodd0 h3N0 hall0
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, pow_zero] at hc; omega
    · exact h0
  have h5c : 5 ∣ 2 * x + 3 := by rw [hc]; exact pow_five_dvd hcpos
  have hno5A : ¬ 5 ∣ x + 1 := by omega
  have hno5B : ¬ 5 ∣ 2 * x + 1 := by omega
  obtain ⟨b, hb⟩ := pow_three_of_odd_not_five hoddB hno5B hallB
  have hb1 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · rw [h0, pow_zero] at hb; omega
    · exact h0
  have hmb : 3 ^ b % 3 = 0 := three_pow_mod_three hb1
  have hno3A : ¬ 3 ∣ x + 1 := by
    intro h3A
    have heq : 2 * (x + 1) = 3 ^ b + 1 := by rw [← hb]; ring
    have h2 : 3 ∣ 2 * (x + 1) := by omega
    rw [heq] at h2
    omega
  obtain ⟨a, ha⟩ := pow_two_of_not_three_five hno3A hno5A hallA
  have ha3 : 3 ≤ a := by
    have hx8 : 8 ≤ 2 ^ a := by rw [← ha]; omega
    by_contra h
    have h2 : a ≤ 2 := by omega
    interval_cases a <;> simp at hx8
  have hkey : 2 ^ (a + 1) = 3 ^ b + 1 := by rw [pow_succ, ← ha, ← hb]; ring
  have h2mod : 2 ^ (a + 1) % 8 = 0 := two_pow_mod_eight (by omega)
  have h3mod : 3 ^ b % 8 = 1 ∨ 3 ^ b % 8 = 3 := three_pow_mod_eight b
  rw [hkey] at h2mod
  omega

/-- With `q` odd, `1 ≤ d < q` and `2 * j + 2 * d = q * (2 * (a + 1))`, the remainder of `j` modulo `q` is `q - d`. -/
theorem mod_two_mul_add_even_neg_gen (j q a d : ℕ) (hq : Odd q) (h : 2 * j + 2 * d = q * (2 * (a + 1)))
    (hd1 : 1 ≤ d) (hdlt : d < q) : j % q = q - d := by
  obtain ⟨e, he⟩ := hq
  subst he
  have key : (2 * e + 1) * (2 * (a + 1)) = 2 * ((2 * e + 1) * a) + 2 * (2 * e + 1) := by ring
  have hj : j = (2 * e + 1) * a + ((2 * e + 1) - d) := by omega
  rw [hj, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : (2 * e + 1) - d < 2 * e + 1)]

/-- **Lucas digit step, even quotient, general offset.** If `q ≥ 5` is odd, `2 * j + 2 * d = q * A` with `A` even,
`1 ≤ d`, and `2 * k + 2 * d < 2 * q`, then `k < j % q`. -/
theorem lucas_digit_even_neg_gen (j q A k d : ℕ) (_hq : 5 ≤ q) (hodd : Odd q) (hA : 2 ∣ A)
    (h : 2 * j + 2 * d = q * A) (hd1 : 1 ≤ d) (hlt : 2 * k + 2 * d < 2 * q) : k < j % q := by
  obtain ⟨a, ha⟩ := hA
  have ha1 : 1 ≤ a := by
    by_contra h0
    have h0' : a = 0 := by omega
    rw [h0'] at ha
    rw [ha] at h
    omega
  obtain ⟨a', ha'⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have hdlt : d < q := by omega
  rw [ha, ha'] at h
  have h1 : j % q = q - d := mod_two_mul_add_even_neg_gen j q a' d hodd h hd1 hdlt
  obtain ⟨e, he⟩ := hodd
  omega

/-! ## The half rows at index 5 -/

/-- On the half row `n = 2 * x + t` with `x` odd, `3 ∤ x`, `x ≥ 7` and `t < 4`, the pair `j = x` is settled at
index 5: a prime `≥ 5` divides `gcd (n.choose 5) (n.choose j)`. -/
theorem i5_half_midpoint (n j x t : ℕ) (hxodd : Odd x) (hx3 : ¬ 3 ∣ x) (hx7 : 7 ≤ x) (ht : t < 4)
    (hn : n = 2 * x + t) (hj : j = x) :
    ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q ∣ Nat.gcd (n.choose 5) (n.choose j) := by
  by_contra bad
  obtain ⟨r, hr⟩ := hxodd
  have finish : ∀ q A k : ℕ, q.Prime → 7 ≤ q → k < 5 → n = q * A + k → k < j % q → False := by
    intro q A k hq h7 hk hnq hdig
    have hl := lucas_witness_thm n 5 j k q hq (by omega : 5 < q) hk
      (by rw [hnq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]) hdig
    exact bad ⟨q, hq, by omega, hl⟩
  have hno2 : ¬ 2 ∣ 2 * x - 3 := by omega
  have hno2' : ¬ 2 ∣ 2 * x - 1 := by omega
  have hno2'' : ¬ 2 ∣ 2 * x + 1 := by omega
  interval_cases t
  · -- t = 0: 2 * j = n, a prime ≥ 7 dividing 2x - 3, k = 3
    obtain ⟨q, hq, h7, hqd⟩ := prime_seven_two_mul_sub_three ⟨r, hr⟩ hx3 (by omega)
    obtain ⟨A, hA⟩ := hqd
    have hqo : Odd q := (Nat.Prime.eq_two_or_odd' hq).resolve_left (by omega)
    have hAo : Odd A := odd_quotient hA hno2
    have hnq : n = q * A + 3 := by omega
    apply finish q A 3 hq h7 (by decide) hnq
    exact lucas_digit_pos j q A 3 3 (by omega : 5 ≤ q) hqo hAo (by decide) (by omega) (by omega)
  · -- t = 1: 2 * j = n - 1, a prime ≥ 7 dividing 2x - 3, k = 4
    obtain ⟨q, hq, h7, hqd⟩ := prime_seven_two_mul_sub_three ⟨r, hr⟩ hx3 (by omega)
    obtain ⟨A, hA⟩ := hqd
    have hqo : Odd q := (Nat.Prime.eq_two_or_odd' hq).resolve_left (by omega)
    have hAo : Odd A := odd_quotient hA hno2
    have hnq : n = q * A + 4 := by omega
    apply finish q A 4 hq h7 (by decide) hnq
    exact lucas_digit_pos j q A 4 3 (by omega : 5 ≤ q) hqo hAo (by decide) (by omega) (by omega)
  · -- t = 2: 2 * j = n - 2
    obtain ⟨q, hq, h7, hqdiv⟩ := prime_seven_of_half_row_two ⟨r, hr⟩ hx3 hx7
    have hqo : Odd q := (Nat.Prime.eq_two_or_odd' hq).resolve_left (by omega)
    rcases hqdiv with hqd | hqd | hqd
    · obtain ⟨B, hB⟩ := hqd
      have hnq : n = q * (2 * B) + 0 := by
        calc n = 2 * x + 2 := hn
          _ = 2 * (x + 1) := by ring
          _ = 2 * (q * B) := by rw [hB]
          _ = q * (2 * B) := by ring
      apply finish q (2 * B) 0 hq h7 (by decide) hnq
      exact lucas_digit_even_neg_gen j q (2 * B) 0 1 (by omega : 5 ≤ q) hqo (dvd_mul_right 2 B) (by rw [hj]; linarith [hn, hnq]) (by decide) (by omega)
    · obtain ⟨A, hA⟩ := hqd
      have hAo : Odd A := odd_quotient hA hno2''
      have hnq : n = q * A + 1 := by omega
      apply finish q A 1 hq h7 (by decide) hnq
      exact lucas_digit_neg j q A 1 1 (by omega : 5 ≤ q) hqo hAo (by decide) (by omega) (by omega)
    · obtain ⟨A, hA⟩ := hqd
      have hAo : Odd A := odd_quotient hA hno2'
      have hnq : n = q * A + 3 := by omega
      apply finish q A 3 hq h7 (by decide) hnq
      exact lucas_digit_pos j q A 3 1 (by omega : 5 ≤ q) hqo hAo (by decide) (by omega) (by omega)
  · -- t = 3: 2 * j = n - 3
    obtain ⟨q, hq, h7, hqdiv⟩ := prime_seven_of_half_row_three ⟨r, hr⟩ hx3 hx7
    have hqo : Odd q := (Nat.Prime.eq_two_or_odd' hq).resolve_left (by omega)
    rcases hqdiv with hqd | hqd | hqd
    · obtain ⟨A, hA⟩ := hqd
      have hAo : Odd A := odd_quotient hA (by omega)
      have hnq : n = q * A + 0 := by omega
      apply finish q A 0 hq h7 (by decide) hnq
      exact lucas_digit_neg j q A 0 3 (by omega : 5 ≤ q) hqo hAo (by decide) (by omega) (by omega)
    · obtain ⟨B, hB⟩ := hqd
      have hnq : n = q * (2 * B) + 1 := by
        calc n = 2 * x + 3 := hn
          _ = 2 * (x + 1) + 1 := by ring
          _ = 2 * (q * B) + 1 := by rw [hB]
          _ = q * (2 * B) + 1 := by ring
      apply finish q (2 * B) 1 hq h7 (by decide) hnq
      exact lucas_digit_even_neg_gen j q (2 * B) 1 1 (by omega : 5 ≤ q) hqo (dvd_mul_right 2 B) (by rw [hj]; linarith [hn, hnq]) (by decide) (by omega)
    · obtain ⟨A, hA⟩ := hqd
      have hAo : Odd A := odd_quotient hA hno2''
      have hnq : n = q * A + 2 := by omega
      apply finish q A 2 hq h7 (by decide) hnq
      exact lucas_digit_neg j q A 2 1 (by omega : 5 ≤ q) hqo hAo (by decide) (by omega) (by omega)

/-- **Half prime-power rows at index 5.** If `n = 2 * p ^ e + t` with `p` a prime `≥ 7`, `e ≥ 1` and `t < 2`, then
a prime `≥ 5` divides `gcd (n.choose 5) (n.choose j)` for every `6 ≤ j ≤ n / 2`. -/
theorem i5_half_prime_power_row_thm (n j p e t : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (he : 0 < e)
    (ht : t < 2) (hn : n = 2 * p ^ e + t) (hj : 6 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q ∣ Nat.gcd (n.choose 5) (n.choose j) := by
  have hpo : Odd p := (Nat.Prime.eq_two_or_odd' hp).resolve_left (by omega)
  have hxodd : Odd (p ^ e) := (Nat.odd_pow_iff (he.ne')).mpr hpo
  have hx3 : ¬ 3 ∣ p ^ e := fun h => absurd (prime_eq_of_dvd_pow_of_prime hp Nat.prime_three h) (by omega)
  have hx7 : 7 ≤ p ^ e := by
    calc 7 ≤ p := hp7
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) (by omega)
  have hpr : ∀ q, q.Prime → q ∣ p ^ e → 5 < q := by
    intro q hq hqx
    rw [prime_eq_of_dvd_pow_of_prime hp hq hqx]
    omega
  by_contra bad
  have hxd : p ^ e ∣ n - t := by rw [hn]; simp
  have hl : p ^ e ∣ j.descFactorial (t + 1) :=
    uniform_shift_gap_law_thm n 5 j t (p ^ e) (by omega) (by omega) hxd hpr bad
  obtain ⟨s, hs, hxs⟩ := prime_pow_dvd_descFactorial hp (by omega : t + 1 ≤ p) (by omega : t + 1 ≤ j) he hl
  obtain ⟨c, hc⟩ := hxs
  have hn2 : 2 * j ≤ 2 * p ^ e + t := by
    have ha : 2 * j ≤ 2 * (n / 2) := Nat.mul_le_mul_left 2 h2
    have hb : 2 * (n / 2) ≤ n := by have := Nat.div_add_mod n 2; omega
    omega
  have hc1 : c = 1 := by
    rcases Nat.eq_zero_or_pos c with hc0 | hcpos
    · rw [hc0, mul_zero] at hc; omega
    · by_contra hne
      have hc2 : 2 ≤ c := by omega
      have hmul : p ^ e * 2 ≤ p ^ e * c := Nat.mul_le_mul_left (p ^ e) hc2
      have hxc : 0 < p ^ e * c := Nat.mul_pos (by omega) hcpos
      have hjc : j = s + p ^ e * c := by omega
      omega
  rw [hc1, mul_one] at hc
  have hjx : j = p ^ e + s := by omega
  have hs0 : s = 0 := by omega
  rw [hs0, add_zero] at hjx
  exact absurd (i5_half_midpoint n j (p ^ e) t hxodd hx3 hx7 (by omega) hn hjx) bad

/-- **Half prime-power midpoints at index 5.** If `n = 2 * p ^ e + t` with `p` a prime `≥ 7`, `e ≥ 1` and `t < 4`,
then a prime `≥ 5` divides `gcd (n.choose 5) (n.choose (p ^ e))`. -/
theorem i5_half_power_midpoint_thm (n p e t : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (he : 0 < e) (ht : t < 4)
    (hn : n = 2 * p ^ e + t) :
    ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q ∣ Nat.gcd (n.choose 5) (n.choose (p ^ e)) := by
  have hpo : Odd p := (Nat.Prime.eq_two_or_odd' hp).resolve_left (by omega)
  have hxodd : Odd (p ^ e) := (Nat.odd_pow_iff (he.ne')).mpr hpo
  have hx3 : ¬ 3 ∣ p ^ e := fun h => absurd (prime_eq_of_dvd_pow_of_prime hp Nat.prime_three h) (by omega)
  have hx7 : 7 ≤ p ^ e := by
    calc 7 ≤ p := hp7
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) (by omega)
  exact i5_half_midpoint n (p ^ e) (p ^ e) t hxodd hx3 hx7 ht hn rfl

/-! ## The covered pairs -/

/-- The rows with a large divisor `u` of primes above `i` and a divisor `v` of `n - 1` of primes above `i` with
`C ^ 2 + 4 ≤ 4 * v`, where `n = C * u`. -/
def LargeDivisorSuccessorRow (i n : ℕ) : Prop :=
  ∃ u v C, n = C * u ∧ (∀ q, q.Prime → q ∣ u → i < q) ∧ v ∣ n - 1 ∧ (∀ q, q.Prime → q ∣ v → i < q) ∧
    C ^ 2 + 4 ≤ 4 * v

/-- The rows `n = C * u` with `4 ∣ C`, `u` odd, `3 ∤ u` or `3 ∣ C`, and `8 * C + 24 ≤ u ^ 2`. -/
def LargeOddDivisorRow (n : ℕ) : Prop :=
  ∃ C u, n = C * u ∧ 4 ∣ C ∧ Odd u ∧ (¬ 3 ∣ u ∨ 3 ∣ C) ∧ 8 * C + 24 ≤ u ^ 2

/-- The rows `n = 2 * p ^ e + t` with `p ≥ 7` prime, `e ≥ 1` and `t < 2`. -/
def HalfPrimePowerRowI5 (n : ℕ) : Prop :=
  ∃ p e t, 7 ≤ p ∧ p.Prime ∧ 0 < e ∧ t < 2 ∧ n = 2 * p ^ e + t

/-- The covered cases of version 0.6.0 (`CoveredR6`), the large odd-divisor rows and the large-divisor successor rows
at index 3. -/
def CoveredR7 (n j : ℕ) : Prop := CoveredR6 n j ∨ LargeOddDivisorRow n ∨ LargeDivisorSuccessorRow 3 n

/-- The covered cases of version 0.6.0 at index 4 (`CoveredI4R6`) and the large-divisor successor rows at index 4. -/
def CoveredI4R7 (n j : ℕ) : Prop := CoveredI4R6 n j ∨ LargeDivisorSuccessorRow 4 n

/-- The pairs `CoveredU n 5 j` of version 0.6.0, the large-divisor successor rows and the half prime-power rows
at index 5. -/
def CoveredI5R7 (n j : ℕ) : Prop := CoveredU n 5 j ∨ LargeDivisorSuccessorRow 5 n ∨ HalfPrimePowerRowI5 n

/-- For `3 < j ≤ n / 2` with `CoveredR7 n j`, a prime `≥ 3` divides `gcd (n.choose 3) (n.choose j)`. -/
theorem covered_r7_thm (n j : ℕ) (hj : 3 < j) (hn : j ≤ n / 2) (hc : CoveredR7 n j) : Common n 3 j := by
  rcases hc with h | ⟨C, u, hn', hC, hodd, h3, hs⟩ | ⟨u, v, C, hn', hpr, hv, hprv, hs⟩
  · exact covered_r6_thm n j hj hn h
  · exact large_odd_divisor_row_of_bound_thm n j C u hn' hC hodd h3 hs (by omega) hn
  · exact large_divisor_successor_row_thm n 3 j u v C (by omega) (by omega) hn hn' hpr hv hprv hs

/-- For `5 ≤ j ≤ n / 2` with `CoveredI4R7 n j`, a prime `≥ 4` divides `gcd (n.choose 4) (n.choose j)`. -/
theorem covered_i4_r7_thm (n j : ℕ) (hj : 5 ≤ j) (h2 : j ≤ n / 2) (hc : CoveredI4R7 n j) :
    ∃ q : ℕ, q.Prime ∧ 4 ≤ q ∧ q ∣ Nat.gcd (n.choose 4) (n.choose j) := by
  rcases hc with h | ⟨u, v, C, hn', hpr, hv, hprv, hs⟩
  · exact covered_i4_r6_thm n j hj h2 h
  · exact large_divisor_successor_row_thm n 4 j u v C (by omega) (by omega) h2 hn' hpr hv hprv hs

/-- For `6 ≤ j ≤ n / 2` with `CoveredI5R7 n j`, a prime `≥ 5` divides `gcd (n.choose 5) (n.choose j)`
(the first clause is the pair-level criterion `CoveredU` of version 0.6.0 at index 5). -/
theorem covered_i5_r7_thm (n j : ℕ) (hj : 6 ≤ j) (h2 : j ≤ n / 2) (hc : CoveredI5R7 n j) :
    ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q ∣ Nat.gcd (n.choose 5) (n.choose j) := by
  rcases hc with h | ⟨u, v, C, hn', hpr, hv, hprv, hs⟩ | ⟨p, e, t, hp7, hp, he, ht, hn'⟩
  · exact covered_uniform_thm n 5 j (by omega) h
  · exact large_divisor_successor_row_thm n 5 j u v C (by omega) (by omega) h2 hn' hpr hv hprv hs
  · exact i5_half_prime_power_row_thm n j p e t hp hp7 he ht hn' hj h2

end Farm699

end
