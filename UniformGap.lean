module

public import Center699
public import Uniform
public import GapLaws
public import RowFamilies
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic

/-!
# Uniform gap laws for every index, index-4 gap laws, and three full-row families

Version 0.6.0.  Every earlier file and every earlier theorem is unchanged.  This module adds thirteen compared
theorems.

Write `C(n, k)` for `n.choose k` and `g(n, i, j)` for `gcd (C(n, i)) (C(n, j))`.  Call `(n, i, j)` a
*counterexample* if no prime `≥ i` divides `g(n, i, j)`; the usable form of a law about counterexamples is always
the contrapositive.  No counterexample is known at any index.

## The uniform gap laws (three theorems)

* `Farm699.uniform_gap_law`        : if every prime factor of `m` exceeds `i`, `m ∣ n.descFactorial i`, `i ≤ j` and
  `(n, i, j)` is a counterexample, then `m ∣ j.descFactorial i`;
* `Farm699.uniform_shift_gap_law`  : if moreover `m ∣ n - t` with `t < i`, then `m ∣ j.descFactorial (t + 1)`;
* `Farm699.covered_uniform`        : the contrapositive of the shifted law, for every index (`CoveredU`).

Both laws are the lemma `extract` of `Center699.lean` at a general index: a divisor of `C(n, i)` coprime to the
gcd divides `C(j, i)`, and `i! * C(n, i) = n.descFactorial i`.  The three gap laws of `GapLaws.lean` are the
instances of the shifted law at `i = 3` without their factor `3` (there the modulus is the whole odd part, and the
factor is kept); at a composite index such as `i = 4` nothing is lost, since a prime dividing `4!` is at most `4`.

## Index 4: the four gap laws and their contrapositive (five theorems)

* `Farm699.i4_gap_law_zero` … `i4_gap_law_three` : if `u` divides one of `n, n - 1, n - 2, n - 3`, `u` is coprime to
  `6`, `4 ≤ j`, and no prime `≥ 4` divides `g(n, 4, j)`, then `u` divides `j`, `j * (j - 1)`, `j * (j - 1) * (j - 2)`
  or `j * (j - 1) * (j - 2) * (j - 3)`;
* `Farm699.covered_i4`              : the contrapositive of the four laws (`CoveredI4`).

## The half prime-power rows at index 4 (one theorem)

* `Farm699.i4_half_prime_power_row` : if `n = 2 * p ^ e + t` with `p` a prime `≥ 5`, `e ≥ 1` and `t < 4`, then a prime
  `≥ 4` divides `g(n, 4, j)` for every `5 ≤ j ≤ n / 2`.

On such a row the shifted law with `m = p ^ e` forces `j = p ^ e + s` with `2 * s ≤ t`, so `j` is `p ^ e`, or
`p ^ e + 1` on the rows `t = 2, 3`.  These one or two pairs are then settled by Lucas' theorem: a prime `q ≥ 5`
dividing `n - k` with `k < 4` divides both coefficients as soon as the last base-`q` digit of `j` exceeds `k`, and
`j` is known modulo `q` because `2 * j = q * A + c` for an explicit small `c`.  The prime `q` comes from the fact
that among two odd numbers `a ≥ 7` and `a + 2` at most one is divisible by `3`, so the other has a prime factor
`≥ 5`.  On the rows `t = 2` and `t = 3` the pair `j = p ^ e` needs one further step, because the digit condition
fails for `q = 5`.  On the row `t = 2`, if no usable prime divides `n - 1` or `n`, then every prime factor of
`2 * p ^ e + 1` is `3` and every prime factor of `p ^ e + 1` is `2`; as `p ^ e + 1 ≥ 6` it is `2 ^ b` with `b ≥ 3`,
so `2 * p ^ e + 1 = 2 ^ (b + 1) - 1` is `7` modulo `8`, while a power of `3` is `1` or `3` modulo `8`.  On the row
`t = 3`, if no usable prime divides `n` or `n - 1` and no prime `≥ 7` divides `n - 2`, the same argument leaves
`2 * p ^ e + 1` a power of `5`, which is `1` or `5` modulo `8`.

## The even-multiple prime-power rows at index 3 (one theorem)

* `Farm699.even_multiple_prime_power_row` : if `4 ∣ C`, `p` is a prime `≥ 5`, `e ≥ 1`, `4 * C ≤ p ^ e` and
  `n = C * p ^ e`, then a prime `≥ 3` divides `g(n, 3, j)` for every `4 ≤ j ≤ n / 2`.

The odd-part law of `GapLaws.lean` forces the gap `d = n - 2 * j` to be a multiple of `p ^ e`, and the `±1` law
then gives `n - 1 ∣ 3 * (d1 ^ 2 - C ^ 2)` for `d = p ^ e * d1`: a nonzero multiple of `n - 1` too small to exist.

## The three prime-power rows at index 4 (one theorem)

* `Farm699.i4_three_prime_power_row` : if `n = 3 * p ^ e + t` with `p` a prime `≥ 5`, `e ≥ 1` and `t < 4`, then a
  prime `≥ 4` divides `g(n, 4, j)` for every `5 ≤ j ≤ n / 2`.

Here the shifted law forces `j = p ^ e + s` with `s ≤ t`, and Lucas' theorem is applied through
`3 * j = (n - k) + (k - t + 3 * s)` for a prime `q ≥ 5` dividing `n - k` with `k ≠ t`: the residue of `j` modulo
`q` is determined by the residue of the quotient modulo `3` (`mod_three_mul`, `mod_three_residue`).

## The covered pairs (two theorems)

* `Farm699.covered_r6`      : `CoveredR5 n j` of `RowFamilies.lean`, or `EvenMultiplePrimePowerRow n` (a row of
  the index-3 family): for `3 < j ≤ n / 2`, a prime `≥ 3` divides `g(n, 3, j)`;
* `Farm699.covered_i4_r6`   : `CoveredI4 n j`, `HalfPrimePowerRowI4 n` or `ThreePrimePowerRowI4 n`: for
  `5 ≤ j ≤ n / 2`, a prime `≥ 4` divides `g(n, 4, j)`.

The full conjecture `Original` remains open, and so does its case `i = 3`.
-/


@[expose] public section

namespace Farm699

/-! ## The uniform gap laws -/

/-- A prime dividing the factorial of `i` is at most `i`. -/
theorem prime_le_of_dvd_factorial {i q : ℕ} (hq : q.Prime) (h : q ∣ i.factorial) : q ≤ i :=
  (Nat.Prime.dvd_factorial hq).mp h

/-- For a counterexample `(n, i, j)`: a divisor of `n.choose i` whose prime factors all exceed `i` is coprime to
the gcd, hence divides `j.choose i`. -/
theorem uniform_extract {n i j m : ℕ} (hij : i ≤ j) (hm : m ∣ n.choose i)
    (hpr : ∀ q, q.Prime → q ∣ m → i < q)
    (hbad : ∀ p, p.Prime → i ≤ p → p ∣ Nat.gcd (n.choose i) (n.choose j) → False) :
    m ∣ j.choose i := by
  have hcg : Nat.Coprime m (Nat.gcd (n.choose i) (n.choose j)) :=
    Nat.coprime_of_dvd (fun q hq hqm hqg => hbad q hq (by have h := hpr q hq hqm; omega) hqg)
  exact coprime_dvd_choose_thm hij hm hcg

/-- The coprimality with the factorial, shared by the two laws. -/
theorem coprime_factorial_of_primes {i m : ℕ} (hpr : ∀ q, q.Prime → q ∣ m → i < q) :
    Nat.Coprime m i.factorial :=
  Nat.coprime_of_dvd (fun q hq hqm hqf => by
    have h1 := hpr q hq hqm
    have h2 := prime_le_of_dvd_factorial hq hqf
    omega)

/-- **Uniform gap law.** If every prime factor of `m` exceeds `i`, `m ∣ n.descFactorial i`, `i ≤ j`, and no prime
`≥ i` divides `gcd (n.choose i) (n.choose j)`, then `m ∣ j.descFactorial i`. -/
theorem uniform_gap_law_thm (n i j m : ℕ) (hij : i ≤ j) (hm : m ∣ n.descFactorial i)
    (hpr : ∀ q, q.Prime → q ∣ m → i < q)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    m ∣ j.descFactorial i := by
  push Not at bad
  have hmc : m ∣ n.choose i := by
    apply (coprime_factorial_of_primes hpr).dvd_mul_left.mp
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact hm
  have h3 := uniform_extract hij hmc hpr bad
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  exact dvd_mul_of_dvd_right h3 _

/-- **Uniform shifted gap law.** If `t < i`, every prime factor of `m` exceeds `i`, `m ∣ n - t`, `i ≤ j`, and no
prime `≥ i` divides `gcd (n.choose i) (n.choose j)`, then `m ∣ j.descFactorial (t + 1)`. -/
theorem uniform_shift_gap_law_thm (n i j t m : ℕ) (hti : t < i) (hij : i ≤ j) (hm : m ∣ n - t)
    (hpr : ∀ q, q.Prime → q ∣ m → i < q)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    m ∣ j.descFactorial (t + 1) := by
  push Not at bad
  have hmc : m ∣ n.choose i := by
    apply (coprime_factorial_of_primes hpr).dvd_mul_left.mp
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
      ← Finset.mul_prod_erase (Finset.range i) (fun s => n - s) (Finset.mem_range.mpr hti)]
    exact dvd_mul_of_dvd_left hm _
  have hcg : Nat.Coprime m (Nat.gcd (n.choose i) (n.choose j)) :=
    Nat.coprime_of_dvd (fun q hq hqm hqg => bad q hq (by have h := hpr q hq hqm; omega) hqg)
  have e : j.descFactorial (t + 1) * n.choose j =
      n.descFactorial (t + 1) * (n - (t + 1)).choose (j - (t + 1)) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    calc (t + 1).factorial * j.choose (t + 1) * n.choose j
        = (t + 1).factorial * (n.choose j * j.choose (t + 1)) := by ring
      _ = (t + 1).factorial * n.choose (t + 1) * (n - (t + 1)).choose (j - (t + 1)) := by
          rw [Nat.choose_mul (show t + 1 ≤ j by omega), mul_assoc]
  have hkey : m ∣ j.descFactorial (t + 1) * n.choose j := by
    rw [e, Nat.descFactorial_eq_prod_range,
      ← Finset.mul_prod_erase (Finset.range (t + 1)) (fun s => n - s)
        (Finset.mem_range.mpr (show t < t + 1 by omega))]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hm _) _
  apply hcg.dvd_of_dvd_mul_right
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd (dvd_mul_of_dvd_right hmc _) hkey

/-- The pairs settled by the shifted gap law at the index `i`: some shift `t < i` and some divisor `m` of `n - t`
whose prime factors all exceed `i` do not divide `j.descFactorial (t + 1)`. -/
def CoveredU (n i j : ℕ) : Prop :=
  ∃ t m, t < i ∧ m ∣ n - t ∧ (∀ q, q.Prime → q ∣ m → i < q) ∧ ¬ m ∣ j.descFactorial (t + 1)

/-- The contrapositive of the shifted gap law, for every index: for `i ≤ j` with `CoveredU n i j`, a prime `≥ i`
divides `gcd (n.choose i) (n.choose j)`. -/
theorem covered_uniform_thm (n i j : ℕ) (hij : i ≤ j) (hc : CoveredU n i j) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  obtain ⟨t, m, ht, hm, hpr, hnd⟩ := hc
  by_contra bad
  exact hnd (uniform_shift_gap_law_thm n i j t m ht hij hm hpr bad)

/-! ## The index-4 gap laws -/

theorem desc_two (a : ℕ) : a.descFactorial 2 = a * (a - 1) := by
  rw [show (2 : ℕ) = 1 + 1 by decide, Nat.descFactorial_succ, Nat.descFactorial_one, mul_comm]

theorem desc_three (a : ℕ) : a.descFactorial 3 = a * (a - 1) * (a - 2) := by
  rw [show (3 : ℕ) = 2 + 1 by decide, Nat.descFactorial_succ, desc_two]
  ring

theorem desc_four (a : ℕ) : a.descFactorial 4 = a * (a - 1) * (a - 2) * (a - 3) := by
  rw [show (4 : ℕ) = 3 + 1 by decide, Nat.descFactorial_succ, desc_three]
  ring

/-- A prime dividing a number coprime to `6` is at least `5`. -/
theorem prime_five_of_coprime_six {q u : ℕ} (hq : q.Prime) (hc : Nat.Coprime u 6) (hqu : q ∣ u) : 5 ≤ q := by
  have h6 : ¬ q ∣ 6 := by
    intro h
    have hg : Nat.gcd u 6 = 1 := hc
    have h1 : q ∣ 1 := by rw [← hg]; exact Nat.dvd_gcd hqu h
    have := Nat.le_of_dvd (by decide : 0 < 1) h1
    have := hq.two_le
    omega
  rcases Nat.Prime.eq_two_or_odd' hq with h2 | ho
  · subst h2
    simp at h6
  · obtain ⟨r, hr⟩ := ho
    have h1 : q ≠ 1 := hq.ne_one
    have h3 : q ≠ 3 := by
      intro h3
      subst h3
      simp at h6
    omega

/-- **Index-4 gap law, shift 0.** If `u ∣ n` is coprime to `6`, `4 ≤ j`, and no prime `≥ 4` divides
`gcd (n.choose 4) (n.choose j)`, then `u ∣ j`. -/
theorem i4_gap_law_zero_thm (n j u : ℕ) (hj : 4 ≤ j) (hu : u ∣ n) (hc : Nat.Coprime u 6)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ 4 ≤ p ∧ p ∣ Nat.gcd (n.choose 4) (n.choose j)) :
    u ∣ j := by
  have h : u ∣ j.descFactorial 1 :=
    uniform_shift_gap_law_thm n 4 j 0 u (by decide) (by omega) (by simpa using hu)
      (fun q hq hqu => by have h5 := prime_five_of_coprime_six hq hc hqu; omega) bad
  simpa [Nat.descFactorial_one] using h

/-- **Index-4 gap law, shift 1.** If `u ∣ n - 1` is coprime to `6`, `4 ≤ j`, and no prime `≥ 4` divides
`gcd (n.choose 4) (n.choose j)`, then `u ∣ j * (j - 1)`. -/
theorem i4_gap_law_one_thm (n j u : ℕ) (hj : 4 ≤ j) (hu : u ∣ n - 1) (hc : Nat.Coprime u 6)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ 4 ≤ p ∧ p ∣ Nat.gcd (n.choose 4) (n.choose j)) :
    u ∣ j * (j - 1) := by
  have h : u ∣ j.descFactorial 2 :=
    uniform_shift_gap_law_thm n 4 j 1 u (by decide) (by omega) hu
      (fun q hq hqu => by have h5 := prime_five_of_coprime_six hq hc hqu; omega) bad
  rw [desc_two] at h
  simpa [mul_comm] using h

/-- **Index-4 gap law, shift 2.** If `u ∣ n - 2` is coprime to `6`, `4 ≤ j`, and no prime `≥ 4` divides
`gcd (n.choose 4) (n.choose j)`, then `u ∣ j * (j - 1) * (j - 2)`. -/
theorem i4_gap_law_two_thm (n j u : ℕ) (hj : 4 ≤ j) (hu : u ∣ n - 2) (hc : Nat.Coprime u 6)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ 4 ≤ p ∧ p ∣ Nat.gcd (n.choose 4) (n.choose j)) :
    u ∣ j * (j - 1) * (j - 2) := by
  have h : u ∣ j.descFactorial 3 :=
    uniform_shift_gap_law_thm n 4 j 2 u (by decide) (by omega) hu
      (fun q hq hqu => by have h5 := prime_five_of_coprime_six hq hc hqu; omega) bad
  rw [desc_three] at h
  simpa [mul_comm, mul_left_comm, mul_assoc] using h

/-- **Index-4 gap law, shift 3.** If `u ∣ n - 3` is coprime to `6`, `4 ≤ j`, and no prime `≥ 4` divides
`gcd (n.choose 4) (n.choose j)`, then `u ∣ j * (j - 1) * (j - 2) * (j - 3)`. -/
theorem i4_gap_law_three_thm (n j u : ℕ) (hj : 4 ≤ j) (hu : u ∣ n - 3) (hc : Nat.Coprime u 6)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ 4 ≤ p ∧ p ∣ Nat.gcd (n.choose 4) (n.choose j)) :
    u ∣ j * (j - 1) * (j - 2) * (j - 3) := by
  have h : u ∣ j.descFactorial 4 :=
    uniform_shift_gap_law_thm n 4 j 3 u (by decide) (by omega) hu
      (fun q hq hqu => by have h5 := prime_five_of_coprime_six hq hc hqu; omega) bad
  rw [desc_four] at h
  simpa [mul_comm, mul_left_comm, mul_assoc] using h

/-- The pairs settled by the four index-4 gap laws. -/
def CoveredI4 (n j : ℕ) : Prop :=
  (∃ u, u ∣ n ∧ Nat.Coprime u 6 ∧ ¬ u ∣ j) ∨
    (∃ u, u ∣ n - 1 ∧ Nat.Coprime u 6 ∧ ¬ u ∣ j * (j - 1)) ∨
    (∃ u, u ∣ n - 2 ∧ Nat.Coprime u 6 ∧ ¬ u ∣ j * (j - 1) * (j - 2)) ∨
    ∃ u, u ∣ n - 3 ∧ Nat.Coprime u 6 ∧ ¬ u ∣ j * (j - 1) * (j - 2) * (j - 3)

/-- The contrapositive of the four index-4 gap laws: for `4 ≤ j` with `CoveredI4 n j`, a prime `≥ 4` divides
`gcd (n.choose 4) (n.choose j)`. -/
theorem covered_i4_thm (n j : ℕ) (hj : 4 ≤ j) (hc : CoveredI4 n j) :
    ∃ p : ℕ, p.Prime ∧ 4 ≤ p ∧ p ∣ Nat.gcd (n.choose 4) (n.choose j) := by
  rcases hc with ⟨u, hu, hcu, hnu⟩ | ⟨u, hu, hcu, hnu⟩ | ⟨u, hu, hcu, hnu⟩ | ⟨u, hu, hcu, hnu⟩
  · by_contra bad
    exact hnu (i4_gap_law_zero_thm n j u hj hu hcu bad)
  · by_contra bad
    exact hnu (i4_gap_law_one_thm n j u hj hu hcu bad)
  · by_contra bad
    exact hnu (i4_gap_law_two_thm n j u hj hu hcu bad)
  · by_contra bad
    exact hnu (i4_gap_law_three_thm n j u hj hu hcu bad)

/-! ## Auxiliary arithmetic for the index-4 row family -/

/-- A number all of whose prime factors equal the prime `r` is a power of `r` (`N = 0` does not satisfy the
hypothesis, since every prime divides `0`). -/
theorem eq_pow_of_primes_eq {N r : ℕ} (hr : r.Prime) (h : ∀ q, q.Prime → q ∣ N → q = r) :
    ∃ a, N = r ^ a := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · exfalso
      subst h0
      have h2 : (2 : ℕ) = r := h 2 Nat.prime_two (dvd_zero 2)
      have h3 : (3 : ℕ) = r := h 3 (by decide) (dvd_zero 3)
      omega
    · by_cases h1 : N = 1
      · exact ⟨0, by rw [h1, pow_zero]⟩
      · obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd h1
        have hqr : q = r := h q hq hqd
        obtain ⟨N', hN'⟩ := hqd
        rw [hqr] at hN'
        have hN'pos : 0 < N' := by
          by_contra hz
          have h0' : N' = 0 := by omega
          rw [h0', mul_zero] at hN'
          omega
        have hlt : N' < N := by
          have hm : N' * 2 ≤ r * N' := by rw [Nat.mul_comm r N']; exact Nat.mul_le_mul_left _ hr.two_le
          rw [hN']
          omega
        obtain ⟨a, ha⟩ := ih N' hlt
          (fun q' hq' hq'N' => h q' hq' (hq'N'.trans ⟨r, ((Nat.mul_comm N' r).trans hN'.symm).symm⟩))
        exact ⟨a + 1, by rw [pow_succ, ← ha, mul_comm, ← hN']⟩

/-- Powers of `2` from the third on are `0` modulo `8`. -/
theorem two_pow_mod_eight {c : ℕ} (hc : 3 ≤ c) : 2 ^ c % 8 = 0 := by
  obtain ⟨d, hd⟩ : ∃ d, c = d + 3 := ⟨c - 3, by omega⟩
  have h : 2 ^ (d + 3) = 8 * 2 ^ d := by rw [pow_add]; ring
  rw [hd, h, Nat.mul_mod_right]

/-- Powers of `3` are `1` or `3` modulo `8`. -/
theorem three_pow_mod_eight (a : ℕ) : 3 ^ a % 8 = 1 ∨ 3 ^ a % 8 = 3 := by
  induction a with
  | zero => simp
  | succ b ih => rcases ih with h | h <;> rw [pow_succ, Nat.mul_mod, h] <;> simp

/-- Powers of `5` are `1` or `5` modulo `8`. -/
theorem five_pow_mod_eight (a : ℕ) : 5 ^ a % 8 = 1 ∨ 5 ^ a % 8 = 5 := by
  induction a with
  | zero => simp
  | succ b ih => rcases ih with h | h <;> rw [pow_succ, Nat.mul_mod, h] <;> simp

/-- If `x + 1` is a power of `2` that is at least `8`, then `2 * x + 1` is `7` modulo `8`. -/
theorem seven_mod_eight {x b : ℕ} (hxb : x + 1 = 2 ^ b) (hb : 3 ≤ b) : (2 * x + 1) % 8 = 7 := by
  have h0 : 2 ^ (b + 1) % 8 = 0 := two_pow_mod_eight (by omega)
  have hpos : 0 < 2 ^ (b + 1) := pow_pos (by decide : (0 : ℕ) < 2) (b + 1)
  have e : 2 * x + 1 = 2 ^ (b + 1) - 1 := by
    rw [pow_succ, ← hxb]
    omega
  rw [e]
  omega

/-- Among two odd numbers `a ≥ 7` and `a + 2`, one has a prime factor `≥ 5`: at most one is divisible by `3`, and
the other is odd, greater than `1` and not divisible by `3`. -/
theorem pair_prime {a : ℕ} (hodd : Odd a) (ha : 7 ≤ a) :
    ∃ q, q.Prime ∧ 5 ≤ q ∧ (q ∣ a ∨ q ∣ a + 2) := by
  by_cases h3 : 3 ∣ a
  · obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show a + 2 ≠ 1 by omega)
    refine ⟨q, hq, ?_, Or.inr hqd⟩
    rcases Nat.Prime.eq_two_or_odd' hq with h2 | ho
    · subst h2
      obtain ⟨r, hr⟩ := hodd
      omega
    · obtain ⟨r, hr⟩ := ho
      have h1 : q ≠ 1 := hq.ne_one
      have h3' : q ≠ 3 := by
        intro h3'
        subst h3'
        omega
      omega
  · obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
    refine ⟨q, hq, ?_, Or.inl hqd⟩
    rcases Nat.Prime.eq_two_or_odd' hq with h2 | ho
    · subst h2
      obtain ⟨r, hr⟩ := hodd
      omega
    · obtain ⟨r, hr⟩ := ho
      have h1 : q ≠ 1 := hq.ne_one
      have h3' : q ≠ 3 := by
        intro h3'
        subst h3'
        exact h3 hqd
      omega

/-- A number that is not even is odd. -/
theorem odd_of_not_two_dvd {A : ℕ} (hA : ¬ 2 ∣ A) : Odd A := by
  rcases Nat.even_or_odd A with he | ho
  · exact absurd (Nat.dvd_iff_mod_eq_zero.mpr (Nat.even_iff.mp he)) hA
  · exact ho

/-- A quotient of an odd number is not even. -/
theorem odd_of_mul_eq_odd {q A b : ℕ} (h : b = q * A) (hb : ¬ 2 ∣ b) : ¬ 2 ∣ A := by
  intro hA
  apply hb
  rw [h]
  exact dvd_mul_of_dvd_right hA q

/-- A quotient of an odd number is odd. -/
theorem odd_quotient {q A b : ℕ} (h : b = q * A) (hb : ¬ 2 ∣ b) : Odd A :=
  odd_of_not_two_dvd (odd_of_mul_eq_odd h hb)

/-- A quotient of an even number by an odd number is even. -/
theorem even_of_mul_eq_even {q A b : ℕ} (h : b = q * A) (hq : Odd q) (hb : 2 ∣ b) : 2 ∣ A := by
  by_contra hA
  obtain ⟨a, ha⟩ := odd_of_not_two_dvd hA
  obtain ⟨e, he⟩ := hq
  have hod : Odd b := ⟨2 * e * a + e + a, by rw [h, he, ha]; ring⟩
  have := Nat.odd_iff.mp hod
  have := Nat.dvd_iff_mod_eq_zero.mp hb
  omega

/-- With `q`, `A`, `c` odd, `c < q` and `2 * j = q * A + c`, the remainder of `j` modulo `q` is `(q + c) / 2`. -/
theorem mod_two_mul_add_pos (j q A c : ℕ) (hq : Odd q) (hA : Odd A) (hc : Odd c) (hclt : c < q)
    (h : 2 * j = q * A + c) : j % q = (q + c) / 2 := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨d, hd⟩ := hc
  obtain ⟨e, he⟩ := hq
  subst ha
  subst hd
  subst he
  have key : (2 * e + 1) * (2 * a + 1) = 2 * ((2 * e + 1) * a) + (2 * e + 1) := by ring
  have hj : j = (2 * e + 1) * a + (e + d + 1) := by omega
  rw [hj, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : e + d + 1 < 2 * e + 1)]
  omega

/-- With `q`, `A`, `c` odd, `c < q` and `2 * j + c = q * A`, the remainder of `j` modulo `q` is `(q - c) / 2`. -/
theorem mod_two_mul_add_neg (j q A c : ℕ) (hq : Odd q) (hA : Odd A) (hc : Odd c) (hclt : c < q)
    (h : 2 * j + c = q * A) : j % q = (q - c) / 2 := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨d, hd⟩ := hc
  obtain ⟨e, he⟩ := hq
  subst ha
  subst hd
  subst he
  have key : (2 * e + 1) * (2 * a + 1) = 2 * ((2 * e + 1) * a) + (2 * e + 1) := by ring
  have hj : j = (2 * e + 1) * a + (e - d) := by omega
  rw [hj, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : e - d < 2 * e + 1)]
  omega

/-- With `q` odd, `A` even and positive, and `2 * j + 2 = q * A`, the remainder of `j` modulo `q` is `q - 1`. -/
theorem mod_two_mul_add_even_neg (j q a : ℕ) (hq : Odd q) (h : 2 * j + 2 = q * (2 * (a + 1))) :
    j % q = q - 1 := by
  obtain ⟨e, he⟩ := hq
  subst he
  have key : (2 * e + 1) * (2 * (a + 1)) = 2 * ((2 * e + 1) * a) + 2 * (2 * e + 1) := by ring
  have hj : j = (2 * e + 1) * a + 2 * e := by omega
  rw [hj, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : 2 * e < 2 * e + 1)]
  omega

/-- **Lucas digit step, positive offset.** If `q ≥ 5` is odd, `q * A = 2 * j - c` with `A`, `c` odd, `c ∈ {1, 3}`
and `2 * k < q + c`, then `k < j % q`. -/
theorem lucas_digit_pos (j q A k c : ℕ) (hq : 5 ≤ q) (hodd : Odd q) (hA : Odd A)
    (hc : c = 1 ∨ c = 3) (h : 2 * j = q * A + c) (hlt : 2 * k < q + c) : k < j % q := by
  rcases hc with hc | hc
  · subst hc
    have h1 : j % q = (q + 1) / 2 := mod_two_mul_add_pos j q A 1 hodd hA (⟨0, by decide⟩ : Odd 1) (by omega) h
    obtain ⟨e, he⟩ := hodd
    omega
  · subst hc
    have h1 : j % q = (q + 3) / 2 := mod_two_mul_add_pos j q A 3 hodd hA (⟨1, by decide⟩ : Odd 3) (by omega) h
    obtain ⟨e, he⟩ := hodd
    omega

/-- **Lucas digit step, negative offset.** If `q ≥ 5` is odd, `q * A = 2 * j + c` with `A`, `c` odd, `c ∈ {1, 3}`
and `2 * k + c < q`, then `k < j % q`. -/
theorem lucas_digit_neg (j q A k c : ℕ) (hq : 5 ≤ q) (hodd : Odd q) (hA : Odd A)
    (hc : c = 1 ∨ c = 3) (h : 2 * j + c = q * A) (hlt : 2 * k + c < q) : k < j % q := by
  rcases hc with hc | hc
  · subst hc
    have h1 : j % q = (q - 1) / 2 := mod_two_mul_add_neg j q A 1 hodd hA (⟨0, by decide⟩ : Odd 1) (by omega) h
    obtain ⟨e, he⟩ := hodd
    omega
  · subst hc
    have h1 : j % q = (q - 3) / 2 := mod_two_mul_add_neg j q A 3 hodd hA (⟨1, by decide⟩ : Odd 3) (by omega) h
    obtain ⟨e, he⟩ := hodd
    omega

/-- **Lucas digit step, even quotient.** If `q ≥ 5` is odd, `q * A = 2 * j + 2` with `A` even and `k ≤ 1`, then
`k < j % q`. -/
theorem lucas_digit_even_neg (j q A k : ℕ) (hq : 5 ≤ q) (hodd : Odd q) (hA : 2 ∣ A)
    (h : 2 * j + 2 = q * A) (hk : k = 0 ∨ k = 1) : k < j % q := by
  obtain ⟨a, ha⟩ := hA
  have ha1 : 1 ≤ a := by
    by_contra h0
    have h0' : a = 0 := by omega
    rw [h0'] at ha
    rw [ha] at h
    omega
  obtain ⟨a', ha'⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  rw [ha, ha'] at h
  have h1 : j % q = q - 1 := mod_two_mul_add_even_neg j q a' hodd h
  obtain ⟨e, he⟩ := hodd
  rcases hk with hk | hk
  · subst hk
    omega
  · subst hk
    omega

/-! ## The index-4 row family -/

/-- **Half prime-power rows at index 4.** If `n = 2 * p ^ e + t` with `p` a prime `≥ 5`, `e ≥ 1` and `t < 4`, then
a prime `≥ 4` divides `gcd (n.choose 4) (n.choose j)` for every `5 ≤ j ≤ n / 2`. -/
theorem i4_half_prime_power_row_thm (n j p e t : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (he : 0 < e)
    (ht : t < 4) (hn : n = 2 * p ^ e + t) (hj : 5 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 4 ≤ q ∧ q ∣ Nat.gcd (n.choose 4) (n.choose j) := by
  by_contra bad
  have hx5 : 5 ≤ p ^ e := by
    calc 5 ≤ p := hp5
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) (by omega)
  have hpr : ∀ q, q.Prime → q ∣ p ^ e → 4 < q := by
    intro q hq hqx
    rw [prime_eq_of_dvd_pow_of_prime hp hq hqx]
    omega
  have hxd : p ^ e ∣ n - t := by rw [hn]; simp
  have hl : p ^ e ∣ j.descFactorial (t + 1) :=
    uniform_shift_gap_law_thm n 4 j t (p ^ e) ht (by omega) hxd hpr bad
  obtain ⟨s, hs, hxs⟩ := prime_pow_dvd_descFactorial hp (by omega : t + 1 ≤ p) (by omega : t + 1 ≤ j) he hl
  clear hl hxd hpr
  generalize hx : p ^ e = x at hn hxs hx5
  obtain ⟨c, hc⟩ := hxs
  have hn2 : 2 * j ≤ 2 * x + t := by omega
  have hc1 : c = 1 := by
    rcases Nat.eq_zero_or_pos c with hc0 | hcpos
    · rw [hc0, mul_zero] at hc
      omega
    · by_contra hne
      have hc2 : 2 ≤ c := by omega
      have hmul : x * 2 ≤ x * c := Nat.mul_le_mul_left x hc2
      have hxc : 0 < x * c := Nat.mul_pos (by omega) hcpos
      have hjc : j = s + x * c := by omega
      omega
  rw [hc1, mul_one] at hc
  have hjx : j = x + s := by omega
  have h2s : 2 * s ≤ t := by omega
  have finish : ∀ q A k : ℕ, q.Prime → 5 ≤ q → k < 4 → n = q * A + k → k < j % q → False := by
    intro q A k hq h5 hk hnq hdig
    have hl := lucas_witness_thm n 4 j k q hq (by omega) hk
      (by rw [hnq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]) hdig
    exact bad ⟨q, hq, by omega, hl⟩
  interval_cases t
  · have hs0 : s = 0 := by omega
    subst hs0
    obtain ⟨q, hq, h5, hqdiv⟩ :=
      pair_prime (a := n - 3) (Nat.odd_iff.mpr (by omega)) (by omega)
    have hqo : Odd q := (Nat.Prime.eq_two_or_odd' hq).resolve_left (by omega)
    rcases hqdiv with hqd | hqd
    · obtain ⟨A, hA⟩ := hqd
      apply finish q A 3 hq h5 (by decide) (by omega)
      exact lucas_digit_pos j q A 3 3 h5 hqo (odd_quotient hA (by omega))
        (by decide) (by omega) (by omega)
    · obtain ⟨A, hA⟩ := hqd
      apply finish q A 1 hq h5 (by decide) (by omega)
      exact lucas_digit_pos j q A 1 1 h5 hqo (odd_quotient hA (by omega))
        (by decide) (by omega) (by omega)
  · have hs0 : s = 0 := by omega
    subst hs0
    obtain ⟨q, hq, h5, hqdiv⟩ :=
      pair_prime (a := n - 2) (Nat.odd_iff.mpr (by omega)) (by omega)
    have hqo : Odd q := (Nat.Prime.eq_two_or_odd' hq).resolve_left (by omega)
    rcases hqdiv with hqd | hqd
    · obtain ⟨A, hA⟩ := hqd
      apply finish q A 2 hq h5 (by decide) (by omega)
      exact lucas_digit_pos j q A 2 1 h5 hqo (odd_quotient hA (by omega))
        (by decide) (by omega) (by omega)
    · obtain ⟨A, hA⟩ := hqd
      apply finish q A 0 hq h5 (by decide) (by omega)
      exact lucas_digit_neg j q A 0 1 h5 hqo (odd_quotient hA (by omega))
        (by decide) (by omega) (by omega)
  · rcases Nat.eq_zero_or_pos s with hs0 | hspos
    · subst hs0
      -- the pair `j = p ^ e`: a prime `≥ 5` divides `n - 1` or `n`
      have key : ∃ q, q.Prime ∧ 5 ≤ q ∧ (q ∣ n - 1 ∨ q ∣ n) := by
        by_contra hcon
        have h1 : ∀ q, q.Prime → q ∣ n - 1 → q = 3 := by
          intro q hq hqd
          rcases Nat.Prime.eq_two_or_odd' hq with h2 | ho
          · subst h2
            omega
          · obtain ⟨r, hr⟩ := ho
            have hlt : q < 5 := by
              by_contra hge
              exact hcon ⟨q, hq, by omega, Or.inl hqd⟩
            have h1' : q ≠ 1 := hq.ne_one
            omega
        obtain ⟨a, ha⟩ := eq_pow_of_primes_eq (r := 3) (by decide) h1
        have ha1 : 1 ≤ a := by
          by_contra h0
          have h0' : a = 0 := by omega
          rw [h0', pow_zero] at ha
          omega
        obtain ⟨a', ha'⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        have h3dvd : 3 ∣ n - 1 := by rw [ha, ha', pow_succ]; exact dvd_mul_of_dvd_right (dvd_refl 3) _
        have h2 : ∀ q, q.Prime → q ∣ x + 1 → q = 2 := by
          intro q hq hqd
          rcases Nat.Prime.eq_two_or_odd' hq with h2 | ho
          · exact h2
          · exfalso
            obtain ⟨c', hc'⟩ := hqd
            have hqn : n = q * (2 * c') := by
              rw [hn]
              calc 2 * x + 2 = 2 * (x + 1) := by ring
                _ = 2 * (q * c') := by rw [hc']
                _ = q * (2 * c') := by ring
            have hlt : q < 5 := by
              by_contra hge
              exact hcon ⟨q, hq, by omega, Or.inr ⟨2 * c', hqn⟩⟩
            obtain ⟨r, hr⟩ := ho
            have h1' : q ≠ 1 := hq.ne_one
            have hq3 : q = 3 := by omega
            subst hq3
            omega
        obtain ⟨b, hb⟩ := eq_pow_of_primes_eq (r := 2) Nat.prime_two h2
        have hb3 : 3 ≤ b := by
          by_contra h
          have hle : b ≤ 2 := by omega
          interval_cases b <;> simp at hb <;> omega
        have h7 := seven_mod_eight hb hb3
        rcases three_pow_mod_eight a with m | m <;> omega
      obtain ⟨q, hq, h5, hqdiv⟩ := key
      have hqo : Odd q := (Nat.Prime.eq_two_or_odd' hq).resolve_left (by omega)
      rcases hqdiv with hqd | hqd
      · obtain ⟨A, hA⟩ := hqd
        apply finish q A 1 hq h5 (by decide) (by omega)
        exact lucas_digit_neg j q A 1 1 h5 hqo (odd_quotient hA (by omega))
          (by decide) (by omega) (by omega)
      · obtain ⟨A, hA⟩ := hqd
        apply finish q A 0 hq h5 (by decide) (by omega)
        exact lucas_digit_even_neg j q A 0 h5 hqo (even_of_mul_eq_even hA hqo (by omega))
          (by omega) (by decide)
    · have hs1 : s = 1 := by omega
      subst hs1
      obtain ⟨q, hq, h5, hqdiv⟩ :=
        pair_prime (a := n - 3) (Nat.odd_iff.mpr (by omega)) (by omega)
      have hqo : Odd q := (Nat.Prime.eq_two_or_odd' hq).resolve_left (by omega)
      rcases hqdiv with hqd | hqd
      · obtain ⟨A, hA⟩ := hqd
        apply finish q A 3 hq h5 (by decide) (by omega)
        exact lucas_digit_pos j q A 3 3 h5 hqo (odd_quotient hA (by omega))
          (by decide) (by omega) (by omega)
      · obtain ⟨A, hA⟩ := hqd
        apply finish q A 1 hq h5 (by decide) (by omega)
        exact lucas_digit_pos j q A 1 1 h5 hqo (odd_quotient hA (by omega))
          (by decide) (by omega) (by omega)
  · rcases Nat.eq_zero_or_pos s with hs0 | hspos
    · subst hs0
      -- the pair `j = p ^ e`: a prime `≥ 5` divides `n` or `n - 1`, or a prime `≥ 7` divides `n - 2`
      have key : ∃ q, q.Prime ∧ 5 ≤ q ∧ (q ∣ n ∨ q ∣ n - 1 ∨ (7 ≤ q ∧ q ∣ n - 2)) := by
        by_contra hcon
        have h3n : 3 ∣ n := by
          obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
          rcases Nat.Prime.eq_two_or_odd' hq with h2 | ho
          · subst h2
            omega
          · obtain ⟨r, hr⟩ := ho
            have hlt : q < 5 := by
              by_contra hge
              exact hcon ⟨q, hq, by omega, Or.inl hqd⟩
            have h1' : q ≠ 1 := hq.ne_one
            have hq3 : q = 3 := by omega
            rw [hq3] at hqd
            exact hqd
        have h3x : 3 ∣ x := by omega
        have h2 : ∀ q, q.Prime → q ∣ x + 1 → q = 2 := by
          intro q hq hqd
          rcases Nat.Prime.eq_two_or_odd' hq with h2 | ho
          · exact h2
          · exfalso
            obtain ⟨c', hc'⟩ := hqd
            have hn1 : n - 1 = 2 * (x + 1) := by omega
            have hqn : n - 1 = q * (2 * c') := by
              rw [hn1]
              calc 2 * (x + 1) = 2 * (q * c') := by rw [hc']
                _ = q * (2 * c') := by ring
            have hlt : q < 5 := by
              by_contra hge
              exact hcon ⟨q, hq, by omega, Or.inr (Or.inl ⟨2 * c', hqn⟩)⟩
            obtain ⟨r, hr⟩ := ho
            have h1' : q ≠ 1 := hq.ne_one
            have hq3 : q = 3 := by omega
            subst hq3
            omega
        obtain ⟨b, hb⟩ := eq_pow_of_primes_eq (r := 2) Nat.prime_two h2
        have hb3 : 3 ≤ b := by
          by_contra h
          have hle : b ≤ 2 := by omega
          interval_cases b <;> simp at hb <;> omega
        have h7 := seven_mod_eight hb hb3
        have h5 : ∀ q, q.Prime → q ∣ 2 * x + 1 → q = 5 := by
          intro q hq hqd
          rcases Nat.Prime.eq_two_or_odd' hq with h2 | ho
          · subst h2
            omega
          · obtain ⟨r, hr⟩ := ho
            have hn2 : n - 2 = 2 * x + 1 := by omega
            have hge : ¬ 7 ≤ q := fun hge => hcon ⟨q, hq, by omega, Or.inr (Or.inr ⟨hge, by rw [hn2]; exact hqd⟩)⟩
            have h1' : q ≠ 1 := hq.ne_one
            have hq3 : q ≠ 3 := by
              intro hq3
              subst hq3
              omega
            omega
        obtain ⟨c', hc'⟩ := eq_pow_of_primes_eq (r := 5) (by decide) h5
        rcases five_pow_mod_eight c' with m | m <;> omega
      obtain ⟨q, hq, h5, hqdiv⟩ := key
      have hqo : Odd q := (Nat.Prime.eq_two_or_odd' hq).resolve_left (by omega)
      rcases hqdiv with hqd | hqd | ⟨h7q, hqd⟩
      · obtain ⟨A, hA⟩ := hqd
        apply finish q A 0 hq h5 (by decide) (by omega)
        exact lucas_digit_neg j q A 0 3 h5 hqo (odd_quotient hA (by omega))
          (by decide) (by omega) (by omega)
      · obtain ⟨A, hA⟩ := hqd
        apply finish q A 1 hq h5 (by decide) (by omega)
        exact lucas_digit_even_neg j q A 1 h5 hqo (even_of_mul_eq_even hA hqo (by omega))
          (by omega) (by decide)
      · obtain ⟨A, hA⟩ := hqd
        apply finish q A 2 hq h5 (by decide) (by omega)
        exact lucas_digit_neg j q A 2 1 h5 hqo (odd_quotient hA (by omega))
          (by decide) (by omega) (by omega)
    · have hs1 : s = 1 := by omega
      subst hs1
      obtain ⟨q, hq, h5, hqdiv⟩ :=
        pair_prime (a := n - 2) (Nat.odd_iff.mpr (by omega)) (by omega)
      have hqo : Odd q := (Nat.Prime.eq_two_or_odd' hq).resolve_left (by omega)
      rcases hqdiv with hqd | hqd
      · obtain ⟨A, hA⟩ := hqd
        apply finish q A 2 hq h5 (by decide) (by omega)
        exact lucas_digit_pos j q A 2 1 h5 hqo (odd_quotient hA (by omega))
          (by decide) (by omega) (by omega)
      · obtain ⟨A, hA⟩ := hqd
        apply finish q A 0 hq h5 (by decide) (by omega)
        exact lucas_digit_neg j q A 0 1 h5 hqo (odd_quotient hA (by omega))
          (by decide) (by omega) (by omega)

/-! ## Even-multiple prime-power rows at index 3

On a row `n = C * p ^ e` with `4 ∣ C` put `x = p ^ e`.  The odd part of `n` is `c * x` with `c` the odd part of `C`,
so the odd-part law gives `x ∣ 3 * d`, hence `x ∣ d`: `d = x * d1` with `d1` even.  As `j ≥ 4`, `d ≤ n - 8`, so
`d1 ≤ C - 2`; as `d ≥ 2`, `d1 ≥ 2`.  The `±1` law gives `n - 1 ∣ 3 * (d ^ 2 - 1)`, and since `C * d = n * d1` this
gives `n - 1 ∣ 3 * (d1 ^ 2 - C ^ 2)`: a nonzero multiple of `n - 1` of absolute value at most `3 * (C ^ 2 - 4)`.
With `4 * C ≤ x` the modulus `C * x - 1` is larger. -/

/-- Every positive number is a power of two times an odd number. -/
theorem exists_two_pow_mul_odd : ∀ C : ℕ, 0 < C → ∃ w c, Odd c ∧ C = 2 ^ w * c := by
  intro C
  induction C using Nat.strong_induction_on with
  | ind C ih =>
    intro hC
    rcases Nat.even_or_odd C with ⟨r, hr⟩ | ho
    · obtain ⟨w, c, hc, hC'⟩ := ih r (by omega) (by omega)
      refine ⟨w + 1, c, hc, ?_⟩
      calc C = r + r := hr
        _ = 2 ^ w * c + 2 ^ w * c := by rw [hC']
        _ = 2 ^ (w + 1) * c := by rw [pow_succ]; ring
    · exact ⟨0, C, ho, by simp⟩

/-- **Even-multiple prime-power rows at index 3.** If `4 ∣ C`, `p` is a prime `≥ 5`, `e ≥ 1`, `4 * C ≤ p ^ e` and
`n = C * p ^ e`, then a prime `≥ 3` divides `gcd (n.choose 3) (n.choose j)` for every `4 ≤ j ≤ n / 2`. -/
theorem even_multiple_prime_power_row_thm (n j C p e : ℕ) (hC : 4 ∣ C) (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : 0 < e) (hx : 4 * C ≤ p ^ e) (hn : n = C * p ^ e) (hj : 4 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  by_contra bad
  have hC0 : 0 < C := by
    by_contra h
    have h0 : C = 0 := by omega
    rw [h0] at hn
    have hn0 : n = 0 := by simp [hn]
    omega
  have hC4 : 4 ≤ C := Nat.le_of_dvd hC0 hC
  generalize hx' : p ^ e = x at hn hx
  have hx16 : 16 ≤ x := by
    calc 16 = 4 * 4 := by ring
      _ ≤ 4 * C := Nat.mul_le_mul_left _ hC4
      _ ≤ x := hx
  rcases Nat.Prime.eq_two_or_odd' hp with h2p | hpo
  · omega
  have hxodd : Odd x := by rw [← hx']; exact (Nat.odd_pow_iff (he.ne')).mpr hpo
  have hnx : 4 * 16 ≤ C * x := Nat.mul_le_mul hC4 hx16
  have hn64 : 64 ≤ n := by rw [hn]; omega
  have hev : 2 ∣ n := by
    rw [hn]; exact dvd_trans (dvd_trans (by decide : 2 ∣ 4) hC) (dvd_mul_right C x)
  obtain ⟨d, hd⟩ : ∃ d, n = 2 * j + d := ⟨n - 2 * j, by omega⟩
  obtain ⟨hd2, hg⟩ := even_gap_law_thm n j d (by omega) (by omega) hev hd bad
  obtain ⟨w, c, hcodd, hCw⟩ := exists_two_pow_mul_odd C hC0
  have hu : c * x * 2 ^ w = n := by rw [hn, hCw]; ring
  obtain hh := odd_part_gap_law_thm n j d (c * x) w (by omega) hd hu (hcodd.mul hxodd) bad
  have hc3 : Nat.Coprime x 3 := by
    rw [← hx']
    exact (Nat.Prime.coprime_pow_of_not_dvd hp
      (fun h => absurd (Nat.le_of_dvd (by decide : 0 < 3) h) (by omega))).symm
  have hxd : x ∣ d := by
    have h1 : x ∣ 3 * d := dvd_trans (dvd_mul_left x c) hh
    exact hc3.dvd_mul_left.mp h1
  obtain ⟨d1, hd1⟩ := hxd
  have hde : 2 ∣ d := by obtain ⟨s, hs⟩ := hev; omega
  have hd1x : 2 ∣ x * d1 := by rw [← hd1]; exact hde
  have hd1e : 2 ∣ d1 := by
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp hd1x with h | h
    · obtain ⟨r, hr⟩ := hxodd; omega
    · exact h
  have hd1ge2 : 2 ≤ d1 := by
    by_contra h
    have h0 : d1 = 0 ∨ d1 = 1 := by omega
    rcases h0 with h0 | h0
    · rw [h0, mul_zero] at hd1; omega
    · rw [h0, mul_one] at hd1; rw [h0] at hd1e; obtain ⟨r, hr⟩ := hxodd; omega
  have hxC : x * C = C * x := Nat.mul_comm x C
  have hdm : x * d1 + 2 * j = n := by rw [hn]; omega
  have hd1lt : d1 < C := by
    apply Nat.lt_of_mul_lt_mul_left
    have hle : x * d1 + 8 ≤ n := by omega
    show x * d1 < x * C
    omega
  -- the ±1 law over the integers
  have hgZ : ((n - 1 : ℕ) : ℤ) ∣ ((3 * (d - 1) * (d + 1) : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr hg
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_sub (by omega : 1 ≤ d),
    Int.natCast_sub (by omega : 1 ≤ n)] at hgZ
  push_cast at hgZ
  obtain ⟨k, hk⟩ := hgZ
  have hCd : ((C : ℕ) : ℤ) * ((d : ℕ) : ℤ) = ((n : ℕ) : ℤ) * ((d1 : ℕ) : ℤ) := by
    have h1 : ((d : ℕ) : ℤ) = ((x : ℕ) : ℤ) * ((d1 : ℕ) : ℤ) := by exact_mod_cast hd1
    have h2 : ((n : ℕ) : ℤ) = ((C : ℕ) : ℤ) * ((x : ℕ) : ℤ) := by exact_mod_cast hn
    rw [h1, h2]; ring
  have hA : ((n : ℕ) : ℤ) - 1 ∣ (3 : ℤ) * ((((n : ℕ) : ℤ) * ((d1 : ℕ) : ℤ)) ^ 2 - ((C : ℕ) : ℤ) ^ 2) := by
    refine ⟨((C : ℕ) : ℤ) ^ 2 * k, ?_⟩
    rw [← hCd]
    linear_combination ((C : ℕ) : ℤ) ^ 2 * hk
  have hB : ((n : ℕ) : ℤ) - 1 ∣ (3 : ℤ) * ((((n : ℕ) : ℤ) * ((d1 : ℕ) : ℤ)) ^ 2 - ((d1 : ℕ) : ℤ) ^ 2) := by
    refine ⟨(3 : ℤ) * (((n : ℕ) : ℤ) + 1) * ((d1 : ℕ) : ℤ) ^ 2, ?_⟩
    ring
  obtain ⟨k', hk'⟩ := Int.dvd_sub hA hB
  have hk'' : (((n : ℕ) : ℤ) - 1) * k' = 3 * (((d1 : ℕ) : ℤ) ^ 2 - ((C : ℕ) : ℤ) ^ 2) := by
    rw [← hk']; ring
  have hd1z : ((d1 : ℕ) : ℤ) < ((C : ℕ) : ℤ) := by exact_mod_cast hd1lt
  have hd1z2 : (2 : ℤ) ≤ ((d1 : ℕ) : ℤ) := by exact_mod_cast hd1ge2
  have hpos : (0 : ℤ) < ((C : ℕ) : ℤ) ^ 2 - ((d1 : ℕ) : ℤ) ^ 2 := by
    have hs : ((C : ℕ) : ℤ) ^ 2 - ((d1 : ℕ) : ℤ) ^ 2 =
        (((C : ℕ) : ℤ) - ((d1 : ℕ) : ℤ)) * (((C : ℕ) : ℤ) + ((d1 : ℕ) : ℤ)) := by ring
    rw [hs]
    have h1 : (0 : ℤ) < ((C : ℕ) : ℤ) - ((d1 : ℕ) : ℤ) := by linarith
    have h2 : (0 : ℤ) < ((C : ℕ) : ℤ) + ((d1 : ℕ) : ℤ) := by positivity
    exact mul_pos h1 h2
  have hZ0 : (3 : ℤ) * (((d1 : ℕ) : ℤ) ^ 2 - ((C : ℕ) : ℤ) ^ 2) ≠ 0 := by linarith
  have hd1sq : (4 : ℤ) ≤ ((d1 : ℕ) : ℤ) ^ 2 := by nlinarith [sq_nonneg (((d1 : ℕ) : ℤ) - 2)]
  have hZabs : |(3 : ℤ) * (((d1 : ℕ) : ℤ) ^ 2 - ((C : ℕ) : ℤ) ^ 2)| ≤ 3 * (((C : ℕ) : ℤ) ^ 2 - 4) := by
    rw [abs_of_nonpos (by nlinarith [hpos] :
      (3 : ℤ) * (((d1 : ℕ) : ℤ) ^ 2 - ((C : ℕ) : ℤ) ^ 2) ≤ 0)]
    nlinarith
  have hnZ : ((n : ℕ) : ℤ) = ((C : ℕ) : ℤ) * ((x : ℕ) : ℤ) := by exact_mod_cast hn
  have hNpos : (0 : ℤ) < ((n : ℕ) : ℤ) - 1 := by omega
  have hCx : (4 : ℤ) * ((C : ℕ) : ℤ) ^ 2 ≤ ((C : ℕ) : ℤ) * ((x : ℕ) : ℤ) := by
    have h1 : (4 : ℤ) * ((C : ℕ) : ℤ) ≤ ((x : ℕ) : ℤ) := by exact_mod_cast hx
    calc (4 : ℤ) * ((C : ℕ) : ℤ) ^ 2 = ((C : ℕ) : ℤ) * (4 * ((C : ℕ) : ℤ)) := by ring
      _ ≤ ((C : ℕ) : ℤ) * ((x : ℕ) : ℤ) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hBlt : 3 * (((C : ℕ) : ℤ) ^ 2 - 4) < ((n : ℕ) : ℤ) - 1 := by
    rw [hnZ]; nlinarith [sq_nonneg ((C : ℕ) : ℤ)]
  exact dvd_abs_bound (((n : ℕ) : ℤ) - 1) _ k' (3 * (((C : ℕ) : ℤ) ^ 2 - 4)) hNpos hk'' hZ0 hZabs hBlt

/-! ## The index-4 row family `n = 3 * p ^ e + t` -/

/-- **Lucas digit step, multiplier three.** If `3 * j = q * A + c`, then for `r = A % 3` one has `3 ∣ q * r + c`
and `j % q = ((q * r + c) / 3) % q`. -/
theorem mod_three_mul (j q A c : ℕ) (h : 3 * j = q * A + c) :
    ∃ r, r < 3 ∧ 3 ∣ q * r + c ∧ j % q = ((q * r + c) / 3) % q := by
  have hA : q * A + c = 3 * (q * (A / 3)) + (q * (A % 3) + c) := by
    conv_lhs => rw [← Nat.div_add_mod A 3]
    ring
  rw [hA] at h
  obtain ⟨u, hu⟩ : ∃ u, q * (A / 3) = u := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, q * (A % 3) = v := ⟨_, rfl⟩
  rw [hu, hv] at h
  obtain ⟨m, hm⟩ : ∃ m, v + c = 3 * m := ⟨j - u, by omega⟩
  have hj : j = u + m := by omega
  subst hu
  subst hv
  refine ⟨A % 3, by omega, ⟨m, hm⟩, ?_⟩
  rw [hj, Nat.mul_add_mod_self_left, Nat.div_eq_of_eq_mul_left (by decide : (0 : ℕ) < 3) (by rw [hm]; ring)]

theorem mod_three_residue {q r m c : ℕ} (hr : r < 3) (hm : q * r + c = 3 * m) (hq : q % 3 = 1) :
    r = (3 - c % 3) % 3 := by
  obtain ⟨b, hb⟩ : ∃ b, q = 3 * b + 1 := ⟨q / 3, by omega⟩
  rw [hb, add_mul, one_mul, mul_assoc] at hm
  obtain ⟨u, hu⟩ : ∃ u, b * r = u := ⟨_, rfl⟩
  rw [hu] at hm
  omega

/-- The residue `r` of `mod_three_mul` when `q % 3 = 2`: it is `c % 3`. -/
theorem mod_three_residue' {q r m c : ℕ} (hr : r < 3) (hm : q * r + c = 3 * m) (hq : q % 3 = 2) :
    r = c % 3 := by
  obtain ⟨b, hb⟩ : ∃ b, q = 3 * b + 2 := ⟨q / 3, by omega⟩
  rw [hb, add_mul, mul_assoc] at hm
  obtain ⟨u, hu⟩ : ∃ u, b * r = u := ⟨_, rfl⟩
  rw [hu] at hm
  omega

/-- The residue `r` of `mod_three_mul` is determined by `q % 3`: it is the unique `ρ < 3` with `3 ∣ q * ρ + c`,
so `j % q = ((q * ρ + c) / 3) % q` for that `ρ`. -/
theorem mod_three_digit (j q A c ρ m : ℕ) (hqp : q.Prime) (h5 : 5 ≤ q) (h : 3 * j = q * A + c)
    (hρ : ρ < 3) (hm : q * ρ + c = 3 * m) : j % q = m % q := by
  have hmod : q % 3 = 1 ∨ q % 3 = 2 := by
    have h3q : ¬ 3 ∣ q := fun h => absurd ((Nat.dvd_prime hqp).mp h) (by omega)
    omega
  obtain ⟨r, hr, hd, hval⟩ := mod_three_mul j q A c h
  obtain ⟨m', hm'⟩ := hd
  have hcong : (q * r) % 3 = (q * ρ) % 3 := by omega
  rw [Nat.mul_mod q r 3, Nat.mul_mod q ρ 3, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hρ] at hcong
  have hru : r = ρ := by
    rcases hmod with h1 | h2
    · rw [h1] at hcong
      omega
    · rw [h2] at hcong
      omega
  subst hru
  rw [hval, Nat.div_eq_of_eq_mul_left (by decide : (0 : ℕ) < 3) (by rw [hm]; ring)]

/-- For an even `y ≥ 1` the odd numbers `y - 1` and `y + 1` are coprime. -/
theorem coprime_even_sub_add {y : ℕ} (hy : Even y) (hy1 : 1 ≤ y) : Nat.Coprime (y - 1) (y + 1) := by
  apply Nat.coprime_of_dvd
  intro q hq hq1 hq2
  have h2 : q ∣ 2 := by
    have heq : (y + 1) - (y - 1) = 2 := by omega
    rw [← heq]
    exact Nat.dvd_sub hq2 hq1
  rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h | h
  · exact hq.ne_one h
  · subst h
    obtain ⟨r, hr⟩ := hy
    omega

theorem eq_one_of_dvd_of_coprime {a b d : ℕ} (h : Nat.Coprime a b) (h1 : d ∣ a) (h2 : d ∣ b) : d = 1 := by
  have hg : Nat.gcd a b = 1 := h
  have hd := Nat.dvd_gcd h1 h2
  rw [hg] at hd
  have hle := Nat.le_of_dvd (by decide : 0 < 1) hd
  have hpos := Nat.pos_of_dvd_of_pos hd (by decide : 0 < 1)
  omega

/-- A prime factor `≥ 5` of an odd number above `1` that is not divisible by `3`. -/
theorem prime_five_of_odd_not_three {N : ℕ} (hN : 1 < N) (ho : Odd N) (h3 : ¬ 3 ∣ N) :
    ∃ q, q.Prime ∧ 5 ≤ q ∧ q ∣ N := by
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
  refine ⟨q, hq, ?_, hqd⟩
  rcases Nat.Prime.eq_two_or_odd' hq with h2 | hod
  · subst h2
    obtain ⟨r, hr⟩ := ho; omega
  · obtain ⟨r, hr⟩ := hod
    have h1 : q ≠ 1 := hq.ne_one
    have h3' : q ≠ 3 := by
      intro h3'
      rw [h3'] at hqd
      exact h3 hqd
    omega

theorem seven_pow_mod_three (c : ℕ) : 7 ^ c % 3 = 1 := by
  rw [Nat.pow_mod]; simp

/-- An odd number above `1` that is `2` modulo `3` has a prime factor `≥ 5` that is not `7`. -/
theorem prime_not_seven_of_two_mod_three {N : ℕ} (_hN : 1 < N) (ho : Odd N) (h2 : N % 3 = 2) :
    ∃ q, q.Prime ∧ 5 ≤ q ∧ q ≠ 7 ∧ q ∣ N := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ q, q.Prime → q ∣ N → q = 7 := by
    intro q hq hqd
    rcases Nat.Prime.eq_two_or_odd' hq with h2p | hod
    · subst h2p
      obtain ⟨r, hr⟩ := ho; omega
    · obtain ⟨r, hr⟩ := hod
      have h1 : q ≠ 1 := hq.ne_one
      have h3' : q ≠ 3 := by
        intro h3'
        subst h3'
        have hmod : N % 3 = 0 := (Nat.dvd_iff_mod_eq_zero).mp hqd
        omega
      by_contra hne
      have h5 : 5 ≤ q := by omega
      exact hcon q hq h5 hne hqd
  obtain ⟨c, hc⟩ := eq_pow_of_primes_eq (r := 7) (by decide) hall
  rw [hc, seven_pow_mod_three] at h2
  omega

theorem five_pow_mod_eight_odd {a : ℕ} (ha : Odd a) : 5 ^ a % 8 = 5 := by
  obtain ⟨b, hb⟩ := ha
  have h : 5 ^ (2 * b + 1) = 5 * 25 ^ b := by rw [pow_succ, pow_mul]; ring
  rw [hb, h, Nat.mul_mod, Nat.pow_mod]
  simp

/-- Powers of `5` at odd exponents are `3`, `5` or `6` modulo `7`: never `1`. -/
theorem five_pow_mod_seven_odd {a : ℕ} (ha : Odd a) :
    5 ^ a % 7 = 5 ∨ 5 ^ a % 7 = 6 ∨ 5 ^ a % 7 = 3 := by
  obtain ⟨b, hb⟩ := ha
  have h4 : ∀ b, 4 ^ b % 7 = 4 ∨ 4 ^ b % 7 = 2 ∨ 4 ^ b % 7 = 1 := by
    intro b
    induction b with
    | zero => simp
    | succ b ih => rcases ih with h | h | h <;> rw [pow_succ, Nat.mul_mod, h] <;> simp
  have h : 5 ^ (2 * b + 1) = 5 * 25 ^ b := by rw [pow_succ, pow_mul]; ring
  rw [hb, h, Nat.mul_mod, Nat.pow_mod]
  have h25 : (25 : ℕ) % 7 = 4 := by decide
  have h5 : (5 : ℕ) % 7 = 5 := by decide
  rw [h25, h5]
  rcases h4 b with h | h | h <;> rw [h] <;> simp

theorem two_pow_mod_three_odd {a : ℕ} (ha : Odd a) : 2 ^ a % 3 = 2 := by
  obtain ⟨b, hb⟩ := ha
  have h : 2 ^ (2 * b + 1) = 2 * 4 ^ b := by rw [pow_succ, pow_mul]; ring
  rw [hb, h, Nat.mul_mod, Nat.pow_mod]
  simp

theorem five_pow_mod_three_even {a : ℕ} (ha : Even a) : 5 ^ a % 3 = 1 := by
  obtain ⟨b, hb⟩ := ha
  have h : 5 ^ (b + b) = 25 ^ b := by rw [← Nat.two_mul, pow_mul]; ring
  rw [hb, h, Nat.pow_mod]
  simp

theorem seven_pow_mod_four (c : ℕ) : 7 ^ c % 4 = 1 ∨ 7 ^ c % 4 = 3 := by
  induction c with
  | zero => simp
  | succ c ih => rcases ih with h | h <;> rw [pow_succ, Nat.mul_mod, h] <;> simp

theorem five_pow_mod_four (a : ℕ) : 5 ^ a % 4 = 1 := by
  rw [Nat.pow_mod]; simp

/-- `2 ≤ 2 ^ m` for `m ≥ 1`. -/
theorem two_le_two_pow {m : ℕ} (hm : 1 ≤ m) : 2 ≤ 2 ^ m := by
  have h : (2 : ℕ) ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  simpa using h

theorem even_two_pow {m : ℕ} (hm : 1 ≤ m) : Even (2 ^ m) :=
  ⟨2 ^ (m - 1), by rw [← Nat.two_mul, ← Nat.pow_succ']; congr 1; omega⟩

/-- `2 ^ m - 1` is odd for `m ≥ 1`. -/
theorem odd_two_pow_sub_one {m : ℕ} (hm : 1 ≤ m) : Odd (2 ^ m - 1) := by
  obtain ⟨v, hv⟩ := even_two_pow hm
  have := two_le_two_pow hm
  exact ⟨v - 1, by omega⟩

/-- `2 ^ m + 1` is odd for `m ≥ 1`. -/
theorem odd_two_pow_add_one {m : ℕ} (hm : 1 ≤ m) : Odd (2 ^ m + 1) := by
  obtain ⟨v, hv⟩ := even_two_pow hm
  exact ⟨v, by omega⟩

/-- A prime other than `3` is not divisible by `3`. -/
theorem not_three_dvd_of_ne {q : ℕ} (hq : q.Prime) (hne : q ≠ 3) : ¬ 3 ∣ q := by
  intro hd
  rcases (Nat.dvd_prime hq).mp hd with h | h
  · omega
  · exact hne h.symm

/-- The key step of the rows `n = 3 * x + 1 = 2 ^ (2 * m)` at index 4: with `x = p ^ e`, `p ≥ 5`, `m ≥ 1` and
`3 * x = (2 ^ m - 1) * (2 ^ m + 1)`, one has `x = 5`. -/
theorem eq_five_of_three_mul_eq {x p e m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 0 < e)
    (hx : p ^ e = x) (hm : 1 ≤ m) (h : 3 * x = (2 ^ m - 1) * (2 ^ m + 1)) : x = 5 := by
  have hx5 : 5 ≤ x := by
    rw [← hx]
    calc 5 ≤ p := hp5
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) (by omega)
  have hx3 : ¬ 3 ∣ x := by
    rw [← hx]; intro hd
    have := prime_eq_of_dvd_pow_of_prime hp Nat.prime_three hd
    omega
  have hcop : Nat.Coprime (2 ^ m - 1) (2 ^ m + 1) :=
    coprime_even_sub_add (even_two_pow hm) (le_trans (by decide : 1 ≤ 2) (two_le_two_pow hm))
  have hA : (2 ^ m - 1) ∣ 3 * x := ⟨2 ^ m + 1, h⟩
  have hB : (2 ^ m + 1) ∣ 3 * x := ⟨2 ^ m - 1, by rw [h]; ring⟩
  have hoddA : Odd (2 ^ m - 1) := odd_two_pow_sub_one hm
  have hoddB : Odd (2 ^ m + 1) := odd_two_pow_add_one hm
  by_cases h3A : 3 ∣ 2 ^ m - 1
  · -- the first factor is a power of `3` dividing `3`: it is `3`
    have h3B : ¬ 3 ∣ 2 ^ m + 1 := by
      intro hd
      have := eq_one_of_dvd_of_coprime hcop h3A hd
      omega
    have hBx : (2 ^ m + 1) ∣ x := by
      have hc3 : Nat.Coprime (2 ^ m + 1) 3 :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3B |>.symm
      have hB' : (2 ^ m + 1) ∣ x * 3 := by rw [Nat.mul_comm x 3]; exact hB
      exact hc3.dvd_mul_right.mp hB'
    have hpA : ¬ p ∣ 2 ^ m - 1 := by
      intro hpA
      obtain ⟨β, hβ⟩ := eq_pow_of_primes_eq hp
        (fun q hq hqd => prime_eq_of_dvd_pow_of_prime hp hq (by rw [hx]; exact hqd.trans hBx))
      have hβ0 : 0 < β := by
        by_contra h0
        have h0' : β = 0 := by omega
        rw [h0', pow_zero] at hβ
        have := two_le_two_pow hm
        omega
      have hpB : p ∣ 2 ^ m + 1 := by
        obtain ⟨β', hβ'⟩ : ∃ β', β = β' + 1 := ⟨β - 1, by omega⟩
        rw [hβ, hβ', Nat.pow_succ']
        exact dvd_mul_right p (p ^ β')
      have := eq_one_of_dvd_of_coprime hcop hpA hpB
      omega
    have hAq : ∀ q, q.Prime → q ∣ 2 ^ m - 1 → q = 3 := by
      intro q hq hqd
      rcases Nat.Prime.eq_two_or_odd' hq with h2 | hod
      · subst h2
        obtain ⟨r, hr⟩ := hoddA; omega
      · obtain ⟨r, hr⟩ := hod
        by_contra hne
        have h1 : q ≠ 1 := hq.ne_one
        have h5 : 5 ≤ q := by omega
        have hqx : q ∣ x := by
          have hcq : Nat.Coprime q 3 :=
            (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (not_three_dvd_of_ne hq hne) |>.symm
          have hA' : q ∣ x * 3 := by rw [Nat.mul_comm x 3]; exact hqd.trans hA
          exact hcq.dvd_mul_right.mp hA'
        have hpe : q ∣ p ^ e := by rw [hx]; exact hqx
        have hqp := prime_eq_of_dvd_pow_of_prime hp hq hpe
        rw [hqp] at hqd
        exact hpA hqd
    obtain ⟨α, hα⟩ := eq_pow_of_primes_eq (r := 3) (by decide) hAq
    have hc : Nat.Coprime (3 ^ α) x := (Nat.Prime.coprime_pow_of_not_dvd Nat.prime_three hx3).symm
    have hA3 : (3 ^ α) ∣ 3 * x := by rw [← hα]; exact hA
    have hd3 : (3 ^ α) ∣ 3 := hc.dvd_mul_right.mp hA3
    have hle : 3 ^ α ≤ 3 := Nat.le_of_dvd (by decide : 0 < 3) hd3
    have hα0 : 0 < α := by
      by_contra h0
      have h0' : α = 0 := by omega
      rw [h0', pow_zero] at hα
      rw [hα] at h3A; omega
    have hα1 : α = 1 := by
      by_contra h
      have h2 : 2 ≤ α := by omega
      have hle2 : 3 ^ 2 ≤ 3 ^ α := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [hα1, pow_one] at hα
    -- `2 ^ m - 1 = 3`, so `3 * x = 3 * (2 ^ m + 1)` and `x = 2 ^ m + 1`
    have hx1 : x = 2 ^ m + 1 := by
      have e1 : 3 * x = 3 * (2 ^ m + 1) := by
        calc 3 * x = (2 ^ m - 1) * (2 ^ m + 1) := h
          _ = 3 * (2 ^ m + 1) := by rw [hα]
      have := Nat.eq_of_mul_eq_mul_left (by decide : (0 : ℕ) < 3) e1
      omega
    have hm2 : 2 ≤ m := by
      by_contra h
      have h1 : m = 1 := by omega
      rw [h1, pow_one] at hα
      omega
    rw [hx1] at h
    obtain ⟨z, hz⟩ : ∃ z, 2 ^ m = z + 4 := ⟨2 ^ m - 4, by omega⟩
    rw [hz] at h
    have e1 : z + 4 - 1 = z + 3 := by omega
    rw [e1] at h
    have e2 : z + 4 + 1 = z + 5 := by omega
    rw [e2] at h
    have h' : (z + 5) * 3 = (z + 5) * (z + 3) := by
      rw [Nat.mul_comm (z + 5) 3, Nat.mul_comm (z + 5) (z + 3)]
      exact h
    have hz0 : z + 3 = 3 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < z + 5) h'.symm
    omega
  · -- the second factor is divisible by `3`: it is a power of `3` dividing `3`, so it is `3`
    have h3B : 3 ∣ 2 ^ m + 1 := by
      rcases (Nat.Prime.dvd_mul Nat.prime_three).mp (by rw [← h]; exact dvd_mul_right 3 x) with hd | hd
      · exact absurd hd h3A
      · exact hd
    have hAx : (2 ^ m - 1) ∣ x := by
      have hc3 : Nat.Coprime (2 ^ m - 1) 3 :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3A |>.symm
      have hA' : (2 ^ m - 1) ∣ x * 3 := by rw [Nat.mul_comm x 3]; exact hA
      exact hc3.dvd_mul_right.mp hA'
    have hpB : ¬ p ∣ 2 ^ m + 1 := by
      intro hpB
      obtain ⟨α, hα⟩ := eq_pow_of_primes_eq hp
        (fun q hq hqd => prime_eq_of_dvd_pow_of_prime hp hq (by rw [hx]; exact hqd.trans hAx))
      have hα0 : 0 < α := by
        by_contra h0
        have h0' : α = 0 := by omega
        rw [h0', pow_zero] at hα
        rw [hα] at h
        have hB3 : 2 ^ m + 1 = 3 := by omega
        rw [hB3] at h
        have hx1 : x = 1 := by simp at h; omega
        omega
      have hpA : p ∣ 2 ^ m - 1 := by
        obtain ⟨α', hα'⟩ : ∃ α', α = α' + 1 := ⟨α - 1, by omega⟩
        rw [hα, hα', Nat.pow_succ']
        exact dvd_mul_right p (p ^ α')
      have := eq_one_of_dvd_of_coprime hcop hpA hpB
      omega
    have hBq : ∀ q, q.Prime → q ∣ 2 ^ m + 1 → q = 3 := by
      intro q hq hqd
      rcases Nat.Prime.eq_two_or_odd' hq with h2 | hod
      · subst h2
        obtain ⟨r, hr⟩ := hoddB; omega
      · obtain ⟨r, hr⟩ := hod
        by_contra hne
        have h1 : q ≠ 1 := hq.ne_one
        have h5 : 5 ≤ q := by omega
        have hqx : q ∣ x := by
          have hcq : Nat.Coprime q 3 :=
            (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (not_three_dvd_of_ne hq hne) |>.symm
          have hB' : q ∣ x * 3 := by rw [Nat.mul_comm x 3]; exact hqd.trans hB
          exact hcq.dvd_mul_right.mp hB'
        have hpe : q ∣ p ^ e := by rw [hx]; exact hqx
        have hqp := prime_eq_of_dvd_pow_of_prime hp hq hpe
        rw [hqp] at hqd
        exact hpB hqd
    obtain ⟨β, hβ⟩ := eq_pow_of_primes_eq (r := 3) (by decide) hBq
    have hc : Nat.Coprime (3 ^ β) x := (Nat.Prime.coprime_pow_of_not_dvd Nat.prime_three hx3).symm
    have hB3 : (3 ^ β) ∣ 3 * x := by rw [← hβ]; exact hB
    have hd3 : (3 ^ β) ∣ 3 := hc.dvd_mul_right.mp hB3
    have hle : 3 ^ β ≤ 3 := Nat.le_of_dvd (by decide : 0 < 3) hd3
    have hβ0 : 0 < β := by
      by_contra h0
      have h0' : β = 0 := by omega
      rw [h0', pow_zero] at hβ
      rw [hβ] at h3B; omega
    have hβ1 : β = 1 := by
      by_contra h
      have h2 : 2 ≤ β := by omega
      have hle2 : 3 ^ 2 ≤ 3 ^ β := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [hβ1, pow_one] at hβ
    -- `2 ^ m + 1 = 3`: the first factor is `1` and `x = 1`
    have hA1 : 2 ^ m - 1 = 1 := by omega
    rw [hA1, hβ] at h
    have hx1 : x = 1 := by omega
    omega

/-- **Three prime-power rows at index 4.** If `n = 3 * p ^ e + t` with `p` a prime `≥ 5`, `e ≥ 1` and `t < 4`, then
a prime `≥ 4` divides `gcd (n.choose 4) (n.choose j)` for every `5 ≤ j ≤ n / 2`. -/
theorem i4_three_prime_power_row_thm (n j p e t : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (he : 0 < e)
    (ht : t < 4) (hn : n = 3 * p ^ e + t) (hj : 5 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 4 ≤ q ∧ q ∣ Nat.gcd (n.choose 4) (n.choose j) := by
  by_contra bad
  have hx5 : 5 ≤ p ^ e := by
    calc 5 ≤ p := hp5
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) (by omega)
  have hpr : ∀ q, q.Prime → q ∣ p ^ e → 4 < q := by
    intro q hq hqx
    rw [prime_eq_of_dvd_pow_of_prime hp hq hqx]
    omega
  generalize hx : p ^ e = x at hn hpr
  have hx5' : 5 ≤ x := by rw [← hx]; exact hx5
  rcases Nat.Prime.eq_two_or_odd' hp with h2p | hpo
  · omega
  have hxodd : Odd x := by rw [← hx]; exact (Nat.odd_pow_iff (he.ne')).mpr hpo
  have hxd : x ∣ n - t := by rw [hn]; simp
  have hl : x ∣ j.descFactorial (t + 1) :=
    uniform_shift_gap_law_thm n 4 j t x ht (by omega) hxd hpr bad
  obtain ⟨s, hs, hxs⟩ :=
    prime_pow_dvd_descFactorial hp (by omega : t + 1 ≤ p) (by omega : t + 1 ≤ j) he (by rw [hx]; exact hl)
  rw [hx] at hxs
  have hsle : s ≤ t := by omega
  obtain ⟨a, ha⟩ : ∃ a, j = a * x + s :=
    ⟨(j - s) / x, by
      have hd := Nat.div_mul_cancel hxs
      calc j = (j - s) + s := by omega
        _ = ((j - s) / x) * x + s := by rw [hd]⟩
  have ha1 : a = 1 := by
    by_contra h
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · rw [h0, zero_mul] at ha; omega
    · have hage2 : 2 ≤ a := by omega
      have hx2 : 2 * x ≤ a * x := Nat.mul_le_mul_right x hage2
      have hn2 : 2 * j ≤ n := by omega
      have hn3 : n = 3 * x + t := hn
      omega
  rw [ha1, one_mul] at ha
  have finish : ∀ q A A₂ k c ρ m : ℕ, q.Prime → 5 ≤ q → k < 4 → n = q * A + k → 3 * j = q * A₂ + c →
      ρ < 3 → q * ρ + c = 3 * m → k < m → m < q → False := by
    intro q A A₂ k c ρ m hq h5 hk hnq h hρ hm hkm hmq
    have hd : k < j % q := by
      rw [mod_three_digit j q A₂ c ρ m hq h5 h hρ hm, Nat.mod_eq_of_lt hmq]
      exact hkm
    have hl := lucas_witness_thm n 4 j k q hq (by omega) hk
      (by rw [hnq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]) hd
    exact bad ⟨q, hq, by omega, hl⟩
  have hmod3 : ∀ {q : ℕ}, q.Prime → 5 ≤ q → q % 3 = 1 ∨ q % 3 = 2 := by
    intro q hq h5
    have h3q : ¬ 3 ∣ q := fun h => absurd ((Nat.dvd_prime hq).mp h) (by omega)
    omega
  interval_cases t
  · -- `t = 0`: `j = x`; any prime `q ≥ 5` dividing `n - 2 = 3 * x - 2` works with `k = 2`
    have hs0 : s = 0 := by omega
    rw [hs0, add_zero] at ha
    have hoddN2 : Odd (3 * x - 2) := by
      obtain ⟨r, hr⟩ := hxodd
      simp only [Nat.odd_iff]
      omega
    have h3N2 : ¬ 3 ∣ 3 * x - 2 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
    obtain ⟨q, hq, h5, hqd⟩ :=
      prime_five_of_odd_not_three (N := 3 * x - 2) (by omega) hoddN2 h3N2
    obtain ⟨A, hA⟩ := hqd
    have hA' : 3 * x - 2 = q * A := hA
    have hnq : n = q * A + 2 := by rw [hn]; omega
    have h3j : 3 * j = q * A + 2 := by
      calc 3 * j = 3 * x := by rw [ha]
        _ = (3 * x - 2) + 2 := by omega
        _ = q * A + 2 := by rw [hA']
    obtain ⟨r, hr, hd, _⟩ := mod_three_mul j q A 2 h3j
    obtain ⟨m, hm⟩ := hd
    rcases hmod3 hq h5 with h1 | h2
    · rw [mod_three_residue hr hm h1] at hm
      have hm' : q * 1 + 2 = 3 * m := by simpa using hm
      exact finish q A A 2 2 1 m hq h5 (by decide) hnq h3j (by decide) hm' (by omega) (by omega)
    · rw [mod_three_residue' hr hm h2] at hm
      have hm' : q * 2 + 2 = 3 * m := by simpa using hm
      exact finish q A A 2 2 2 m hq h5 (by decide) hnq h3j (by decide) hm' (by omega) (by omega)
  · -- `t = 1`: `j = x + s`, `s ≤ 1`; a prime `q ≥ 5` dividing `n` works with `k = 0`; else `n = 2 ^ a`
    have hs1 : s ≤ 1 := by omega
    by_cases hex : ∃ q, q.Prime ∧ 5 ≤ q ∧ q ∣ n
    · obtain ⟨q, hq, h5, hqd⟩ := hex
      obtain ⟨A, hA⟩ := hqd
      have hqn : q ∣ n := ⟨A, hA⟩
      have hnq : n = q * A + 0 := by rw [← hA]; ring
      have hpos : 0 < j % q := by
        by_contra h0
        have h0' : j % q = 0 := by omega
        have hjq : q ∣ j := Nat.dvd_of_mod_eq_zero h0'
        interval_cases s
        · have h3j : 3 * j = n - 1 := by rw [hn, ha]; omega
          have h3q : q ∣ n - 1 := by rw [← h3j]; exact dvd_mul_of_dvd_right hjq 3
          have heq : n - (n - 1) = 1 := by omega
          have h1 : q ∣ 1 := by rw [← heq]; exact Nat.dvd_sub hqn h3q
          have := Nat.le_of_dvd (by decide : 0 < 1) h1
          omega
        · have h3j : 3 * j = n + 2 := by rw [hn, ha]; omega
          have h3q : q ∣ n + 2 := by rw [← h3j]; exact dvd_mul_of_dvd_right hjq 3
          have heq : (n + 2) - n = 2 := by omega
          have h2' : q ∣ 2 := by rw [← heq]; exact Nat.dvd_sub h3q hqn
          have := Nat.le_of_dvd (by decide : 0 < 2) h2'
          omega
      have hl := lucas_witness_thm n 4 j 0 q hq (by omega) (by decide)
        (by rw [hnq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]) hpos
      exact bad ⟨q, hq, by omega, hl⟩
    · push Not at hex
      have hall : ∀ q, q.Prime → q ∣ n → q = 2 := by
        intro q hq hqn
        rcases Nat.Prime.eq_two_or_odd' hq with h2 | hod
        · exact h2
        · exfalso
          obtain ⟨r, hr⟩ := hod
          have h1 : q ≠ 1 := hq.ne_one
          have h3 : q ≠ 3 := by
            intro h3'
            rw [h3'] at hqn
            have hmod : n % 3 = 0 := (Nat.dvd_iff_mod_eq_zero).mp hqn
            omega
          have h5 : 5 ≤ q := by omega
          exact hex q hq h5 hqn
      obtain ⟨a, ha2⟩ := eq_pow_of_primes_eq (r := 2) Nat.prime_two hall
      have hna : 3 * x + 1 = 2 ^ a := by rw [← ha2, hn]
      have hmod3 : 2 ^ a % 3 = 1 := by rw [← hna]; omega
      have hae : Even a := by
        rcases Nat.even_or_odd a with ⟨b, hb⟩ | hoa
        · exact ⟨b, hb⟩
        · exfalso
          rw [two_pow_mod_three_odd hoa] at hmod3
          omega
      obtain ⟨m, hm⟩ := hae
      have hmp : 0 < m := by
        by_contra h
        have h0 : m = 0 := by omega
        rw [h0] at hm
        rw [hm] at hna
        simp at hna
        omega
      have hx5e : x = 5 := eq_five_of_three_mul_eq hp hp5 he hx hmp (by
        have e1 : 2 ^ a = (2 ^ m) ^ 2 := by rw [hm, ← Nat.pow_mul]; congr 1; omega
        have e2 : (2 ^ m) ^ 2 - 1 = (2 ^ m + 1) * (2 ^ m - 1) := Nat.sq_sub_sq (2 ^ m) 1
        have key : 3 * x = (2 ^ m + 1) * (2 ^ m - 1) := by
          rw [← e2, ← e1, ← hna]
          omega
        rw [Nat.mul_comm (2 ^ m - 1) (2 ^ m + 1)]
        exact key)
      have hq7 : (7 : ℕ).Prime := by decide
      have hnq : n = 7 * 2 + 2 := by omega
      have hl := lucas_witness_thm n 4 j 2 7 hq7 (by decide) (by decide)
        (by rw [hnq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by decide)])
        (by rw [Nat.mod_eq_of_lt (by omega : j < 7)]; omega)
      exact bad ⟨7, hq7, by decide, hl⟩
  · -- `t = 2`: `j = x + s`, `s ≤ 2`; a prime `q ≥ 5` dividing `n` works with `k = 0`
    have hoddN : Odd n := by
      obtain ⟨r, hr⟩ := hxodd
      simp only [Nat.odd_iff]
      rw [hn]
      omega
    have h3N : ¬ 3 ∣ n := by
      rw [Nat.dvd_iff_mod_eq_zero]
      rw [hn]
      omega
    obtain ⟨q, hq, h5, hqd⟩ := prime_five_of_odd_not_three (N := n) (by omega) hoddN h3N
    obtain ⟨A, hA⟩ := hqd
    have hqn : q ∣ n := ⟨A, hA⟩
    have hnq : n = q * A + 0 := by rw [← hA]; ring
    have hpos : 0 < j % q := by
      by_contra h0
      have h0' : j % q = 0 := by omega
      have hjq : q ∣ j := Nat.dvd_of_mod_eq_zero h0'
      interval_cases s
      · have h3j : 3 * j = n - 2 := by rw [hn, ha]; omega
        have h3q : q ∣ n - 2 := by rw [← h3j]; exact dvd_mul_of_dvd_right hjq 3
        have heq : n - (n - 2) = 2 := by omega
        have h2' : q ∣ 2 := by rw [← heq]; exact Nat.dvd_sub hqn h3q
        have := Nat.le_of_dvd (by decide : 0 < 2) h2'
        omega
      · have h3j : 3 * j = n + 1 := by rw [hn, ha]; omega
        have h3q : q ∣ n + 1 := by rw [← h3j]; exact dvd_mul_of_dvd_right hjq 3
        have heq : (n + 1) - n = 1 := by omega
        have h1 : q ∣ 1 := by rw [← heq]; exact Nat.dvd_sub h3q hqn
        have := Nat.le_of_dvd (by decide : 0 < 1) h1
        omega
      · have h3j : 3 * j = n + 4 := by rw [hn, ha]; omega
        have h3q : q ∣ n + 4 := by rw [← h3j]; exact dvd_mul_of_dvd_right hjq 3
        have heq : (n + 4) - n = 4 := by omega
        have h4' : q ∣ 4 := by rw [← heq]; exact Nat.dvd_sub h3q hqn
        have := Nat.le_of_dvd (by decide : 0 < 4) h4'
        omega
    have hl := lucas_witness_thm n 4 j 0 q hq (by omega) (by decide)
      (by rw [hnq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]) hpos
    exact bad ⟨q, hq, by omega, hl⟩
  · -- `t = 3`: `j = x + s`, `s ≤ 3`
    rcases Nat.eq_zero_or_pos s with hs0 | hspos
    · rw [hs0, add_zero] at ha
      -- `j = x`: a prime `q ≥ 5` with `q ≠ 5` dividing `n - 1` works with `k = 1`
      by_cases hex : ∃ q, q.Prime ∧ 5 ≤ q ∧ q ≠ 5 ∧ q ∣ n - 1
      · obtain ⟨q, hq, h5, hne, hqd⟩ := hex
        obtain ⟨A, hA⟩ := hqd
        have hnq : n = q * A + 1 := by omega
        have hApos : 1 ≤ A := by
          by_contra h
          have h0 : A = 0 := by omega
          rw [h0, mul_zero] at hA
          omega
        obtain ⟨A', hA'⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
        rw [hA'] at hA
        have hA2 : n - 1 = q * A' + q := by rw [hA]; ring
        have h3j : 3 * j = q * A' + (q - 2) := by
          omega
        obtain ⟨r, hr, hd, _⟩ := mod_three_mul j q A' (q - 2) h3j
        obtain ⟨m, hm⟩ := hd
        rcases hmod3 hq h5 with h1 | h2
        · have hres : r = 1 := by rw [mod_three_residue hr hm h1]; omega
          rw [hres] at hm
          exact finish q A A' 1 (q - 2) 1 m hq h5 (by decide) hnq h3j (by decide) hm (by omega) (by omega)
        · have hres : r = 0 := by rw [mod_three_residue' hr hm h2]; omega
          rw [hres] at hm
          exact finish q A A' 1 (q - 2) 0 m hq h5 (by decide) hnq h3j (by decide) hm (by omega) (by omega)
      · push Not at hex
        have hoddN1 : Odd (n - 1) := by
          obtain ⟨r, hr⟩ := hxodd
          simp only [Nat.odd_iff]
          rw [hn]
          omega
        have hall : ∀ q, q.Prime → q ∣ n - 1 → q = 5 := by
          intro q hq hqd
          rcases Nat.Prime.eq_two_or_odd' hq with h2 | hod
          · subst h2
            obtain ⟨r, hr⟩ := hoddN1; omega
          · obtain ⟨r, hr⟩ := hod
            by_contra hne
            have h1 : q ≠ 1 := hq.ne_one
            have h3 : q ≠ 3 := by
              intro h3'
              rw [h3'] at hqd
              have hmod : (n - 1) % 3 = 0 := (Nat.dvd_iff_mod_eq_zero).mp hqd
              omega
            have h5 : 5 ≤ q := by omega
            exact hex q hq h5 hne hqd
        obtain ⟨a, ha2⟩ := eq_pow_of_primes_eq (r := 5) (by decide) hall
        have hao : Odd a := by
          rcases Nat.even_or_odd a with ⟨b, hb⟩ | hoa
          · exfalso
            have hmod : 5 ^ a % 3 = 1 := five_pow_mod_three_even ⟨b, hb⟩
            have hmod2 : (n - 1) % 3 = 5 ^ a % 3 := by rw [ha2]
            omega
          · exact hoa
        have hage3 : 3 ≤ a := by
          obtain ⟨ra, hra⟩ := hao
          by_contra h
          have h1 : a = 1 := by omega
          rw [h1, pow_one] at ha2
          omega
        -- `n - 2 = 5 ^ a - 1` has a prime factor that is not `7`
        obtain ⟨q, hq, h5, hne, hqd⟩ : ∃ q, q.Prime ∧ 5 ≤ q ∧ q ≠ 7 ∧ q ∣ n - 2 := by
          by_contra hcon
          push Not at hcon
          have hpos2 : 0 < n - 2 := by omega
          obtain ⟨w, c, hcodd, hcw⟩ := exists_two_pow_mul_odd (n - 2) hpos2
          have hcall : ∀ q, q.Prime → q ∣ c → q = 7 := by
            intro q hq hqc
            rcases Nat.Prime.eq_two_or_odd' hq with h2 | hod
            · subst h2
              obtain ⟨r, hr⟩ := hcodd; omega
            · obtain ⟨r, hr⟩ := hod
              have h1 : q ≠ 1 := hq.ne_one
              have h3 : q ≠ 3 := by
                intro h3'
                rw [h3'] at hqc
                have hmod : (n - 2) % 3 = 0 := (Nat.dvd_iff_mod_eq_zero).mp (dvd_trans hqc ⟨2 ^ w, by rw [hcw]; ring⟩)
                omega
              have h5 : 5 ≤ q := by omega
              by_contra hne
              exact hcon q hq h5 hne (dvd_trans hqc ⟨2 ^ w, by rw [hcw]; ring⟩)
          obtain ⟨c', hc'⟩ := eq_pow_of_primes_eq (r := 7) (by decide) hcall
          have hrel : 5 ^ a = 2 ^ w * 7 ^ c' + 1 := by
            have h1 : n - 1 = 5 ^ a := ha2
            have h2 : n - 2 = 2 ^ w * c := hcw
            rw [hc'] at h2
            omega
          rcases Nat.eq_zero_or_pos c' with hc0 | hcpos
          · -- `c' = 0`: `5 ^ a = 2 ^ w + 1`, impossible for `a ≥ 3`
            rw [hc0, pow_zero, mul_one] at hrel
            have h8a : 5 ^ a % 8 = 5 := five_pow_mod_eight_odd hao
            by_cases hw2 : w = 2
            · have h5' : 5 ^ a = 5 ^ 1 := by rw [hrel, hw2]; norm_num
              have ha1 : a = 1 := Nat.pow_right_injective (by decide : 1 < 5) h5'
              omega
            · rcases Nat.lt_or_ge w 3 with hw | hw
              · interval_cases w <;> rw [hrel] at h8a <;> omega
              · rw [hrel, Nat.add_mod, two_pow_mod_eight hw, Nat.zero_add] at h8a
                omega
          · obtain ⟨d, hd⟩ : ∃ d, c' = d + 1 := ⟨c' - 1, by omega⟩
            have h7 : 7 ^ c' % 7 = 0 := by rw [hd, pow_succ, Nat.mul_mod_left]
            rcases Nat.lt_or_ge w 3 with hw | hw
            · interval_cases w
              · have h4a : 5 ^ a % 4 = 1 := five_pow_mod_four a
                have hrel' : 5 ^ a = 7 ^ c' + 1 := by rw [pow_zero, one_mul] at hrel; exact hrel
                rcases seven_pow_mod_four c' with h | h <;>
                  rw [hrel', Nat.add_mod, h] at h4a <;> omega
              · have h4a : 5 ^ a % 4 = 1 := five_pow_mod_four a
                have hrel' : 5 ^ a = 2 * 7 ^ c' + 1 := by rw [pow_one] at hrel; exact hrel
                rcases seven_pow_mod_four c' with h | h <;>
                  rw [hrel', Nat.add_mod, Nat.mul_mod, h] at h4a <;> omega
              · rcases five_pow_mod_seven_odd hao with h | h | h <;>
                  rw [hrel, Nat.add_mod, Nat.mul_mod, h7, Nat.mul_zero, Nat.zero_mod,
                    Nat.zero_add] at h <;> omega
            · have h8a : 5 ^ a % 8 = 5 := five_pow_mod_eight_odd hao
              rw [hrel, Nat.add_mod, Nat.mul_mod, two_pow_mod_eight hw, Nat.zero_mul, Nat.zero_mod,
                Nat.zero_add] at h8a
              omega
        obtain ⟨A, hA⟩ := hqd
        have hnq : n = q * A + 2 := by omega
        have hApos : 1 ≤ A := by
          by_contra h
          have h0 : A = 0 := by omega
          rw [h0, mul_zero] at hA
          omega
        obtain ⟨A', hA'⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
        rw [hA'] at hA
        have hA2 : n - 2 = q * A' + q := by rw [hA]; ring
        have h3j : 3 * j = q * A' + (q - 1) := by
          omega
        obtain ⟨r, hr, hd, _⟩ := mod_three_mul j q A' (q - 1) h3j
        obtain ⟨m, hm⟩ := hd
        rcases hmod3 hq h5 with h1 | h2
        · have hres : r = 0 := by rw [mod_three_residue hr hm h1]; omega
          rw [hres] at hm
          exact finish q A A' 2 (q - 1) 0 m hq h5 (by decide) hnq h3j (by decide) hm (by omega) (by omega)
        · have hres : r = 1 := by rw [mod_three_residue' hr hm h2]; omega
          rw [hres] at hm
          exact finish q A A' 2 (q - 1) 1 m hq h5 (by decide) hnq h3j (by decide) hm (by omega) (by omega)
    · -- `s ≥ 1`: a prime `q ≥ 5` with `q ≠ 7` dividing `n - 1` works with `k = 1`
      have hoddN1 : Odd (n - 1) := by
        obtain ⟨r, hr⟩ := hxodd
        simp only [Nat.odd_iff]
        rw [hn]
        omega
      have hmodN1 : (n - 1) % 3 = 2 := by rw [hn]; omega
      obtain ⟨q, hq, h5, hne, hqd⟩ :=
        prime_not_seven_of_two_mod_three (by omega : 1 < n - 1) hoddN1 hmodN1
      obtain ⟨A, hA⟩ := hqd
      have hnq : n = q * A + 1 := by omega
      have h3j : 3 * j = q * A + (3 * s - 2) := by
        omega
      obtain ⟨r, hr, hd, _⟩ := mod_three_mul j q A (3 * s - 2) h3j
      obtain ⟨m, hm⟩ := hd
      rcases hmod3 hq h5 with h1 | h2
      · have hres : r = 2 := by rw [mod_three_residue hr hm h1]; omega
        rw [hres] at hm
        exact finish q A A 1 (3 * s - 2) 2 m hq h5 (by decide) hnq h3j (by decide) hm (by omega) (by omega)
      · have hres : r = 1 := by rw [mod_three_residue' hr hm h2]; omega
        rw [hres] at hm
        exact finish q A A 1 (3 * s - 2) 1 m hq h5 (by decide) hnq h3j (by decide) hm (by omega) (by omega)

/-! ## The covered pairs of version 0.6.0 -/

/-- The rows `n = C * p ^ e` with `4 ∣ C`, `p ≥ 5` prime, `e ≥ 1` and `4 * C ≤ p ^ e`. -/
def EvenMultiplePrimePowerRow (n : ℕ) : Prop :=
  ∃ C p e, 4 ∣ C ∧ 5 ≤ p ∧ p.Prime ∧ 0 < e ∧ 4 * C ≤ p ^ e ∧ n = C * p ^ e

/-- The covered cases of version 0.5.0 (`CoveredR5`) and the even-multiple prime-power rows. -/
def CoveredR6 (n j : ℕ) : Prop := CoveredR5 n j ∨ EvenMultiplePrimePowerRow n

/-- The covered pairs of versions 0.2.0 to 0.5.0 (`CoveredR5`) together with the even-multiple prime-power rows:
for `3 < j ≤ n / 2` with `CoveredR6 n j`, a prime `≥ 3` divides `gcd (n.choose 3) (n.choose j)`. -/
theorem covered_r6_thm (n j : ℕ) (hj : 3 < j) (hn : j ≤ n / 2) (hc : CoveredR6 n j) : Common n 3 j := by
  rcases hc with h | ⟨C, p, e, hC, hp5, hp, he, hx, hn'⟩
  · exact covered_r5_thm n j hj hn h
  · exact even_multiple_prime_power_row_thm n j C p e hC hp hp5 he hx hn' (by omega) hn

/-- The rows `n = 2 * p ^ e + t` with `p ≥ 5` prime, `e ≥ 1` and `t < 4`. -/
def HalfPrimePowerRowI4 (n : ℕ) : Prop :=
  ∃ p e t, 5 ≤ p ∧ p.Prime ∧ 0 < e ∧ t < 4 ∧ n = 2 * p ^ e + t

/-- The rows `n = 3 * p ^ e + t` with `p ≥ 5` prime, `e ≥ 1` and `t < 4`. -/
def ThreePrimePowerRowI4 (n : ℕ) : Prop :=
  ∃ p e t, 5 ≤ p ∧ p.Prime ∧ 0 < e ∧ t < 4 ∧ n = 3 * p ^ e + t

/-- The pairs that `CoveredI4` settles and the two index-4 row families. -/
def CoveredI4R6 (n j : ℕ) : Prop :=
  CoveredI4 n j ∨ HalfPrimePowerRowI4 n ∨ ThreePrimePowerRowI4 n

/-- For `5 ≤ j ≤ n / 2` with `CoveredI4R6 n j`, a prime `≥ 4` divides `gcd (n.choose 4) (n.choose j)`. -/
theorem covered_i4_r6_thm (n j : ℕ) (hj : 5 ≤ j) (h2 : j ≤ n / 2) (hc : CoveredI4R6 n j) :
    ∃ q : ℕ, q.Prime ∧ 4 ≤ q ∧ q ∣ Nat.gcd (n.choose 4) (n.choose j) := by
  rcases hc with h | ⟨p, e, t, hp5, hp, he, ht, hn⟩ | ⟨p, e, t, hp5, hp, he, ht, hn⟩
  · exact covered_i4_thm n j (by omega) h
  · exact i4_half_prime_power_row_thm n j p e t hp hp5 he ht hn hj h2
  · exact i4_three_prime_power_row_thm n j p e t hp hp5 he ht hn hj h2

end Farm699

end
