module

public import GapLaws
public import Mathlib.Tactic

/-!
# Further row families at index $i = 3$, and the covered pairs of version 0.5.0

Rows `n` on which a prime `≥ 3` divides `gcd (n.choose 3) (n.choose j)` for every `4 ≤ j ≤ n / 2`, obtained
from the two gap laws of `GapLaws.lean`:

* `Farm699.half_odd_multiple_prime_power_row` : `n = 2 * c * p ^ e + 2` with `c` odd, `p ≥ 5` prime, `e ≥ 1`,
  `n ≥ 16` and `p ^ e ≥ 48 * c ^ 2` (the half prime-power rows of version 0.4.0 are `c = 1`, without the size
  condition);
* `Farm699.odd_multiple_prime_power_row`     : `n = c * p ^ e + 1` with `c` odd, `p ≥ 5` prime, `e ≥ 1`, `4 ∣ n`,
  `n ≥ 16` and `p ^ e ≥ 24 * c ^ 2 - 6 * c + 1` (the three prime-power rows of version 0.4.0 are `c = 3`, without
  the size condition).

On a half row put `x = p ^ e`; `c * x` is the odd part of `n - 2`, so the half law gives `x ∣ d(d - 2)(d + 2)` and,
as in version 0.4.0, `d = 2 * (x * q + t - 1)` with `t < 3` and `0 ≤ q < c`.  The `±1` law gives
`2 * c * x + 1 ∣ 3 * (d ^ 2 - 1)`, and the identity `half_c_identity` turns this into
`2 * c * x + 1 ∣ 12 * ((q - 2 * c * (t - 1)) ^ 2 - c ^ 2)`: a nonzero multiple of the modulus `2 * c * x + 1`
whose absolute value is at most `96 * c ^ 2`.  With `p ^ e ≥ 48 * c ^ 2` the modulus exceeds `96 * c ^ 2`.

On a row `n = c * x + 1` with `4 ∣ n` put `Q = (c * x - 1) / 2`, the odd part of `n - 2`.  The `±1` law gives
`x ∣ (d - 1)(d + 1)`, so `d = t * x + 1` or `d = t * x - 1` with `1 ≤ t ≤ c - 1` and `t` odd (since `d` is even);
the half law gives `Q ∣ 3 * d * (d - 2)(d + 2)`, and the identities `odd_c_identity_plus` and `odd_c_identity_minus`
turn this into `Q ∣ 3 * (t + 3 * c) * (t + c) * (t - c)` or `Q ∣ 3 * (t - 3 * c) * (t - c) * (t + c)`: a nonzero
multiple of `Q` whose absolute value is at most `3 * (4 * c - 2) * (c ^ 2 - 1)` (a bound that is attained at
`c = 3`, `t = 1`) or at most `9 * c * (c ^ 2 - 1)`, respectively; with `p ^ e ≥ 24 * c ^ 2 - 6 * c + 1` the
modulus `Q` exceeds both bounds.

The three polynomial identities `half_c_identity`, `odd_c_identity_plus` and `odd_c_identity_minus` behind the two
arguments are compared as well.  `Farm699.covered_r5` collects the covered cases of version 0.4.0 with the
contrapositives of all three gap laws.
The case `i = 3` is **not** closed: the constants are those the proofs give, and the rows without a large prime
power in `n - 1` or in the odd part of `n - 2` are not covered.
-/

@[expose] public section

namespace Farm699

/-! ## Auxiliary lemmas -/

/-- A nonzero multiple of `M` of absolute value at most `B` does not exist when `B < M`. -/
theorem dvd_abs_bound (M Z k B : ℤ) (hM : 0 < M) (hk : M * k = Z) (hZ0 : Z ≠ 0) (hZ : |Z| ≤ B)
    (hB : B < M) : False := by
  have hk0 : k ≠ 0 := by
    intro h
    rw [h, mul_zero] at hk
    exact hZ0 hk.symm
  have hk1 : 1 ≤ |k| := by
    rcases lt_or_ge k 1 with h | h
    · rw [abs_of_neg (by omega : k < 0)]
      omega
    · rw [abs_of_nonneg (by omega : 0 ≤ k)]
      omega
  have h1 : M * |k| = |Z| := by rw [← hk, abs_mul, abs_of_pos hM]
  have h2 : M * 1 ≤ M * |k| := mul_le_mul_of_nonneg_left hk1 hM.le
  have := abs_nonneg Z
  linarith

/-- If `x` is odd and `t * x` is odd, then `t` is odd. -/
theorem odd_of_odd_mul_odd {t x : ℕ} (_hx : Odd x) (h : Odd (t * x)) : Odd t := by
  rcases Nat.even_or_odd t with hu | h'
  · obtain ⟨u, hu⟩ := hu
    obtain ⟨w, hw⟩ : Even (t * x) := Even.mul_right ⟨u, hu⟩ x
    obtain ⟨w', hw'⟩ := h
    omega
  · exact h'

/-- The polynomial identity behind the half rows `n = 2 * c * x + 2`. -/
theorem half_c_identity_thm (c x q t : ℤ) :
    4 * c ^ 2 * ((2 * (x * q + t - 1)) ^ 2 - 1) =
      (2 * c * x + 1) * (4 * q ^ 2 * (2 * c * x - 1) + 16 * c * q * (t - 1)) +
        4 * ((q - 2 * c * (t - 1)) ^ 2 - c ^ 2) := by
  ring

/-- The polynomial identity behind the rows `n = c * x + 1` for the gap `d = t * x + 1`. -/
theorem odd_c_identity_plus_thm (c x t : ℤ) :
    c ^ 3 * ((t * x + 1) * ((t * x + 1) ^ 2 - 4)) =
      (c * x - 1) * (t ^ 3 * ((c * x) ^ 2 + c * x + 1) + 3 * t ^ 2 * c * (c * x + 1) - t * c ^ 2) +
        (t + 3 * c) * (t + c) * (t - c) := by
  ring

/-- The polynomial identity behind the rows `n = c * x + 1` for the gap `d = t * x - 1`. -/
theorem odd_c_identity_minus_thm (c x t : ℤ) :
    c ^ 3 * ((t * x - 1) * ((t * x - 1) ^ 2 - 4)) =
      (c * x - 1) * (t ^ 3 * ((c * x) ^ 2 + c * x + 1) - 3 * t ^ 2 * c * (c * x + 1) - t * c ^ 2) +
        (t - 3 * c) * (t - c) * (t + c) := by
  ring

/-- The size contradiction of the half rows: `96 * c ^ 2 < 2 * c * x + 1` when `48 * c ^ 2 ≤ x` and `1 ≤ c`. -/
theorem half_row_size_bound (c x : ℤ) (hc1 : 1 ≤ c) (hx : 48 * c ^ 2 ≤ x) :
    96 * c ^ 2 < 2 * c * x + 1 := by
  have hc0 : 0 ≤ c := by linarith
  have h1 := mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hc1)
  have h2 := mul_nonneg hc0 (sub_nonneg.mpr hx)
  nlinarith

/-- The size estimates of the rows `n = c * x + 1` with `c * x - 1 = 2 * Q`. -/
theorem row_size_bound (c x Q : ℤ) (hc1 : 1 ≤ c) (hx : 24 * c ^ 2 - 6 * c + 1 ≤ x)
    (hQ : c * x - 1 = 2 * Q) : 3 * (4 * c - 2) * (c ^ 2 - 1) < Q ∧ 9 * c * (c ^ 2 - 1) < Q := by
  have hc0 : 0 ≤ c := by linarith
  have h1 := mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hc1)
  have h2 := mul_nonneg hc0 (sub_nonneg.mpr hx)
  have h3 := sq_nonneg (c - 1)
  constructor <;> nlinarith

/-- Bound for the gap `t * x + 1`: `(t + 3 * c) * (c ^ 2 - t ^ 2) ≤ (4 * c - 2) * (c ^ 2 - 1)`. -/
theorem bound_plus (c t : ℤ) (ht1 : 1 ≤ t) (htc : t ≤ c - 2) :
    (t + 3 * c) * (c ^ 2 - t ^ 2) ≤ (4 * c - 2) * (c ^ 2 - 1) := by
  have hA : 0 ≤ t + 3 * c := by linarith
  have hB : 0 ≤ c ^ 2 - t ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (by linarith : t ≤ c)) (by linarith : 0 ≤ c + t)]
  have hB1 : c ^ 2 - t ^ 2 ≤ c ^ 2 - 1 := by nlinarith [sq_nonneg (t - 1)]
  have h1 : (t + 3 * c) * (c ^ 2 - t ^ 2) ≤ (4 * c - 2) * (c ^ 2 - t ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hB
  have h2 : (4 * c - 2) * (c ^ 2 - t ^ 2) ≤ (4 * c - 2) * (c ^ 2 - 1) :=
    mul_le_mul_of_nonneg_left hB1 (by linarith)
  linarith

/-- Bound for the gap `t * x - 1`: `(3 * c - t) * (c ^ 2 - t ^ 2) ≤ 3 * c * (c ^ 2 - 1)`. -/
theorem bound_minus (c t : ℤ) (ht1 : 1 ≤ t) (htc : t ≤ c - 1) :
    (3 * c - t) * (c ^ 2 - t ^ 2) ≤ 3 * c * (c ^ 2 - 1) := by
  have hA : 0 ≤ 3 * c - t := by linarith
  have hB : 0 ≤ c ^ 2 - t ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (by linarith : t ≤ c)) (by linarith : 0 ≤ c + t)]
  have hB1 : c ^ 2 - t ^ 2 ≤ c ^ 2 - 1 := by nlinarith [sq_nonneg (t - 1)]
  have h1 : (3 * c - t) * (c ^ 2 - t ^ 2) ≤ 3 * c * (c ^ 2 - t ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hB
  have h2 : 3 * c * (c ^ 2 - t ^ 2) ≤ 3 * c * (c ^ 2 - 1) :=
    mul_le_mul_of_nonneg_left hB1 (by linarith)
  linarith

/-! ## Half rows `n = 2 * c * p ^ e + 2` -/

set_option maxHeartbeats 1600000 in
/-- **Half rows with a large prime power.** If `c` is positive and odd, `p` is a prime `≥ 5`, `e ≥ 1`,
`n = 2 * c * p ^ e + 2`, `16 ≤ n` and `48 * c ^ 2 ≤ p ^ e`, then a prime `≥ 3` divides
`gcd (n.choose 3) (n.choose j)` for every `4 ≤ j ≤ n / 2`. -/
theorem half_odd_multiple_prime_power_row_thm (n j c p e : ℕ) (hc1 : 1 ≤ c) (hc : Odd c)
    (hp : p.Prime) (hp5 : 5 ≤ p) (he : 0 < e) (hn : n = 2 * c * p ^ e + 2)
    (hx : 48 * c ^ 2 ≤ p ^ e) (h16 : 16 ≤ n) (hj : 4 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  by_contra bad
  rcases Nat.Prime.eq_two_or_odd' hp with h2p | hpo
  · omega
  generalize hx' : p ^ e = x at hn hx
  have hx5 : 5 ≤ x := by
    rw [← hx']
    calc 5 ≤ p := by omega
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) (by omega)
  have hxodd : Odd x := by
    rw [← hx']; exact (Nat.odd_pow_iff (he.ne')).mpr hpo
  have hn' : n = 2 * (c * x) + 2 := by rw [hn]; ring
  have hev : 2 ∣ n := ⟨c * x + 1, by rw [hn]; ring⟩
  obtain ⟨d, hd⟩ : ∃ d, n = 2 * j + d := ⟨n - 2 * j, by omega⟩
  obtain ⟨hd2, hg⟩ := even_gap_law_thm n j d (by omega) (by omega) hev hd bad
  -- the half law with `c * x`, the odd part of `n - 2`
  have hcodd : Odd (c * x) := hc.mul hxodd
  have hu : c * x * 2 ^ 1 = n - 2 := by
    rw [pow_one, hn]
    have h : 2 * c * x + 2 - 2 = 2 * c * x := by omega
    rw [h]
    ring
  obtain hh := half_gap_law_thm n j d (c * x) 1 (by omega) hd hu hcodd bad
  have hx3 : Nat.Coprime 3 x := by
    rw [← hx']
    exact Nat.Prime.coprime_pow_of_not_dvd hp
      (fun h => absurd (Nat.le_of_dvd (by decide : 0 < 3) h) (by omega))
  have hxh : x ∣ 3 * (d * (d - 2) * (d + 2)) := by
    simpa [mul_assoc] using dvd_trans (dvd_mul_left x c) hh
  have hxp : x ∣ d * (d - 2) * (d + 2) := hx3.symm.dvd_mul_left.mp hxh
  have hde : 2 ∣ d := by
    obtain ⟨s, hs⟩ := hev
    omega
  obtain ⟨d', hd'⟩ := hde
  subst hd'
  have hd'x : d' + 3 ≤ c * x := by omega
  have hX : 2 * d' * (2 * d' - 2) * (2 * d' + 2) = 8 * ((d' + 1).descFactorial 3) := by
    rw [descFactorial_three, show 2 * d' - 2 = 2 * (d' - 1) by omega,
      show 2 * d' + 2 = 2 * (d' + 1) by omega]
    ring
  rw [hX] at hxp
  have hc8 : Nat.Coprime x 8 := by
    rw [← hx']; exact (Nat.Prime.coprime_pow_of_not_dvd hp (odd_prime_not_dvd_two_pow hp hpo 3)).symm
  have hdesc : x ∣ (d' + 1).descFactorial 3 := hc8.dvd_mul_left.mp hxp
  have hdesc' : p ^ e ∣ (d' + 1).descFactorial 3 := by rw [hx']; exact hdesc
  have hcx5 : 5 ≤ c * x := by simpa using Nat.mul_le_mul hc1 hx5
  have hd'2 : 2 ≤ d' := by
    by_contra h
    have hd1 : d' = 1 := by omega
    rw [hd1] at hg
    have h9 : n - 1 ∣ 9 := by simpa using hg
    have := Nat.le_of_dvd (by decide : 0 < 9) h9
    omega
  obtain ⟨t, ht, hpt⟩ := prime_pow_dvd_descFactorial hp (by omega : 3 ≤ p) (by omega : 3 ≤ d' + 1) he hdesc'
  rw [hx'] at hpt
  -- `q` with `d' + 1 - t = q * x` and `q < c`
  have hq : (d' + 1 - t) / x < c := by
    by_contra h
    have hge : c ≤ (d' + 1 - t) / x := by omega
    have hle : c * x ≤ (d' + 1 - t) / x * x := Nat.mul_le_mul_right x hge
    have heq : (d' + 1 - t) / x * x = d' + 1 - t := Nat.div_mul_cancel hpt
    have hle' : c * x ≤ d' + 1 - t := by rw [← heq]; exact hle
    omega
  obtain ⟨q, hqdef⟩ : ∃ q, (d' + 1 - t) / x = q := ⟨_, rfl⟩
  rw [hqdef] at hq
  have hqx : q * x = d' + 1 - t := by rw [← hqdef]; exact Nat.div_mul_cancel hpt
  have hq0 : (0 : ℤ) ≤ (q : ℤ) := by exact_mod_cast Nat.zero_le q
  have hqc : (q : ℤ) ≤ (c : ℤ) - 1 := by
    have h : ((q : ℤ) + 1) ≤ (c : ℤ) := by exact_mod_cast (show q + 1 ≤ c by omega)
    linarith
  have hc1z : (1 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc1
  have hxz : (48 : ℤ) * (c : ℤ) ^ 2 ≤ (x : ℤ) := by exact_mod_cast hx
  have hc0 : (0 : ℤ) ≤ (c : ℤ) := by linarith
  have hx0 : (0 : ℤ) < (x : ℤ) := by exact_mod_cast (show 0 < x by omega)
  -- `d = 2 * (x * q + t - 1)` over the integers
  have hd'z : ((d' : ℕ) : ℤ) = (x : ℤ) * (q : ℤ) + (t : ℤ) - 1 := by
    have h1 : t ≤ d' + 1 := by have := hqx; omega
    have h2z : ((q * x : ℕ) : ℤ) = ((d' + 1 - t : ℕ) : ℤ) := by exact_mod_cast hqx
    rw [Int.natCast_sub h1] at h2z
    push_cast at h2z ⊢
    rw [mul_comm ((x : ℕ) : ℤ) ((q : ℕ) : ℤ)]
    omega
  -- the ±1 law over the integers
  rw [hn] at hg
  have hn1 : 2 * c * x + 2 - 1 = 2 * c * x + 1 := by omega
  rw [hn1] at hg
  have hcz : ((3 * (2 * d' - 1) * (2 * d' + 1) : ℕ) : ℤ) = (3 : ℤ) * (((d' : ℕ) : ℤ) ^ 2 * 4 - 1) := by
    zify [show 1 ≤ 2 * d' by omega]
    ring
  have hgz : ((2 * c * x + 1 : ℕ) : ℤ) ∣ ((3 * (2 * d' - 1) * (2 * d' + 1) : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr hg
  rw [hcz] at hgz
  push_cast at hgz
  obtain ⟨k, hk⟩ := hgz
  have hid := half_c_identity_thm (c : ℤ) (x : ℤ) (q : ℤ) (t : ℤ)
  rw [← hd'z] at hid
  -- the divisibility `2 * c * x + 1 ∣ 12 * ((q - 2 * c * (t - 1)) ^ 2 - c ^ 2)`
  have hM : (2 * (c : ℤ) * (x : ℤ) + 1) ∣
      (12 : ℤ) * (((q : ℤ) - 2 * (c : ℤ) * ((t : ℤ) - 1)) ^ 2 - (c : ℤ) ^ 2) := by
    refine ⟨4 * (c : ℤ) ^ 2 * k -
      3 * (4 * (q : ℤ) ^ 2 * (2 * (c : ℤ) * (x : ℤ) - 1) + 16 * (c : ℤ) * (q : ℤ) * ((t : ℤ) - 1)), ?_⟩
    linear_combination 4 * (c : ℤ) ^ 2 * hk - 3 * hid
  have hMpos : (0 : ℤ) < 2 * (c : ℤ) * (x : ℤ) + 1 := by
    nlinarith [mul_pos (show (0 : ℤ) < (c : ℤ) by linarith) hx0]
  have hBlt : (96 : ℤ) * (c : ℤ) ^ 2 < 2 * (c : ℤ) * (x : ℤ) + 1 :=
    half_row_size_bound (c : ℤ) (x : ℤ) hc1z hxz
  have hdiffeq : ((c : ℤ) - (q : ℤ)) * ((c : ℤ) + (q : ℤ)) = (c : ℤ) ^ 2 - (q : ℤ) ^ 2 := by ring
  have hdiff : (0 : ℤ) ≤ ((c : ℤ) - (q : ℤ)) * ((c : ℤ) + (q : ℤ)) :=
    mul_nonneg (by linarith) (by linarith)
  have hq2 : (q : ℤ) ^ 2 ≤ (c : ℤ) ^ 2 := by linarith
  have hcq : (c : ℤ) * (q : ℤ) ≤ (c : ℤ) ^ 2 := by
    have h1 := mul_nonneg hc0 (show (0 : ℤ) ≤ (c : ℤ) - (q : ℤ) by linarith)
    nlinarith
  have hcq0 : (0 : ℤ) ≤ (c : ℤ) * (q : ℤ) := mul_nonneg hc0 hq0
  clear bad hh hxh hxp hX hc8 hdesc hdesc' hpt hqdef hu hcodd hxodd hev hd2 hn1 hcz hg hk hid
    hp hp5 he h16 h2 hj hd hn hn' hx' hc hx5 hq hqx hd'x hpo
  clear n j p e
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with ht0 | ht0 | ht0
  all_goals clear ht
  · -- `t = 0`: `Z = q ^ 2 + 4 * c * q + 3 * c ^ 2`, `0 < Z ≤ 8 * c ^ 2`
    rw [ht0] at hM
    have hZ : ((q : ℤ) - 2 * (c : ℤ) * (((0 : ℕ) : ℤ) - 1)) ^ 2 - (c : ℤ) ^ 2 =
        (q : ℤ) ^ 2 + 4 * (c : ℤ) * (q : ℤ) + 3 * (c : ℤ) ^ 2 := by ring
    rw [hZ] at hM
    obtain ⟨k', hk'⟩ := hM
    have hZ0 : (12 : ℤ) * ((q : ℤ) ^ 2 + 4 * (c : ℤ) * (q : ℤ) + 3 * (c : ℤ) ^ 2) ≠ 0 := by
      have h2 : (0 : ℤ) ≤ 4 * (c : ℤ) * (q : ℤ) := by nlinarith [mul_nonneg hc0 hq0]
      have h3 : (0 : ℤ) < 3 * (c : ℤ) ^ 2 := by nlinarith
      positivity
    have hZabs : |(12 : ℤ) * ((q : ℤ) ^ 2 + 4 * (c : ℤ) * (q : ℤ) + 3 * (c : ℤ) ^ 2)| ≤
        96 * (c : ℤ) ^ 2 := by
      rw [abs_of_nonneg (by positivity :
        (0 : ℤ) ≤ 12 * ((q : ℤ) ^ 2 + 4 * (c : ℤ) * (q : ℤ) + 3 * (c : ℤ) ^ 2))]
      linarith
    exact dvd_abs_bound _ _ k' (96 * (c : ℤ) ^ 2) hMpos hk'.symm hZ0 hZabs hBlt
  · -- `t = 1`: `Z = q ^ 2 - c ^ 2`, `-c ^ 2 ≤ Z < 0`
    rw [ht0] at hM
    have hZ : ((q : ℤ) - 2 * (c : ℤ) * (((1 : ℕ) : ℤ) - 1)) ^ 2 - (c : ℤ) ^ 2 =
        (q : ℤ) ^ 2 - (c : ℤ) ^ 2 := by ring
    rw [hZ] at hM
    obtain ⟨k', hk'⟩ := hM
    have hpos : (0 : ℤ) < (c : ℤ) ^ 2 - (q : ℤ) ^ 2 := by
      have h1 : (0 : ℤ) < ((c : ℤ) - (q : ℤ)) * ((c : ℤ) + (q : ℤ)) :=
        mul_pos (by linarith) (by linarith)
      linarith
    have hZ0 : (12 : ℤ) * ((q : ℤ) ^ 2 - (c : ℤ) ^ 2) ≠ 0 := by nlinarith
    have hZabs : |(12 : ℤ) * ((q : ℤ) ^ 2 - (c : ℤ) ^ 2)| ≤ 96 * (c : ℤ) ^ 2 := by
      rw [abs_of_nonpos (by nlinarith : (12 : ℤ) * ((q : ℤ) ^ 2 - (c : ℤ) ^ 2) ≤ 0)]
      nlinarith
    exact dvd_abs_bound _ _ k' (96 * (c : ℤ) ^ 2) hMpos hk'.symm hZ0 hZabs hBlt
  · -- `t = 2`: `Z = (c - q) * (3 * c - q)`, `0 < Z ≤ 3 * c ^ 2`
    rw [ht0] at hM
    have hZ : ((q : ℤ) - 2 * (c : ℤ) * (((2 : ℕ) : ℤ) - 1)) ^ 2 - (c : ℤ) ^ 2 =
        ((c : ℤ) - (q : ℤ)) * (3 * (c : ℤ) - (q : ℤ)) := by ring
    rw [hZ] at hM
    obtain ⟨k', hk'⟩ := hM
    have h1 : (0 : ℤ) < (c : ℤ) - (q : ℤ) := by linarith
    have h2 : (0 : ℤ) < 3 * (c : ℤ) - (q : ℤ) := by nlinarith
    have hZ0 : (12 : ℤ) * (((c : ℤ) - (q : ℤ)) * (3 * (c : ℤ) - (q : ℤ))) ≠ 0 := by positivity
    have hZabs : |(12 : ℤ) * (((c : ℤ) - (q : ℤ)) * (3 * (c : ℤ) - (q : ℤ)))| ≤ 96 * (c : ℤ) ^ 2 := by
      rw [abs_of_nonneg (by positivity :
        (0 : ℤ) ≤ 12 * (((c : ℤ) - (q : ℤ)) * (3 * (c : ℤ) - (q : ℤ))))]
      have hqc' : (q : ℤ) ≤ (c : ℤ) := by linarith
      have hqq : (q : ℤ) * (q : ℤ) ≤ (c : ℤ) * (q : ℤ) := mul_le_mul_of_nonneg_right hqc' hq0
      nlinarith [sq_nonneg (c : ℤ)]
    exact dvd_abs_bound _ _ k' (96 * (c : ℤ) ^ 2) hMpos hk'.symm hZ0 hZabs hBlt

/-! ## Rows `n = c * p ^ e + 1` -/

set_option maxHeartbeats 1600000 in
/-- **Rows with a large prime power.** If `c` is positive and odd, `p` is a prime `≥ 5`, `e ≥ 1`,
`n = c * p ^ e + 1`, `4 ∣ n`, `16 ≤ n` and `24 * c ^ 2 - 6 * c + 1 ≤ p ^ e`, then a prime `≥ 3` divides
`gcd (n.choose 3) (n.choose j)` for every `4 ≤ j ≤ n / 2`. -/
theorem odd_multiple_prime_power_row_thm (n j c p e : ℕ) (hc1 : 1 ≤ c) (hc : Odd c)
    (hp : p.Prime) (hp5 : 5 ≤ p) (he : 0 < e) (hn : n = c * p ^ e + 1) (h4 : 4 ∣ n)
    (hx : 24 * c ^ 2 - 6 * c + 1 ≤ p ^ e) (h16 : 16 ≤ n) (hj : 4 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  by_contra bad
  rcases Nat.Prime.eq_two_or_odd' hp with h2p | hpo
  · omega
  generalize hx' : p ^ e = x at hn hx
  have hx5 : 5 ≤ x := by
    rw [← hx']
    calc 5 ≤ p := by omega
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) (by omega)
  have hxodd : Odd x := by
    rw [← hx']; exact (Nat.odd_pow_iff (he.ne')).mpr hpo
  have hev : 2 ∣ n := dvd_trans (by decide) h4
  obtain ⟨d, hd⟩ : ∃ d, n = 2 * j + d := ⟨n - 2 * j, by omega⟩
  obtain ⟨hd2, hg⟩ := even_gap_law_thm n j d (by omega) (by omega) hev hd bad
  -- `n - 2 = 2 * Q` with `Q` odd: the odd part of `n - 2`
  obtain ⟨r, hr⟩ := h4
  obtain ⟨Q, hQ⟩ : ∃ Q, c * x - 1 = 2 * Q := ⟨2 * r - 1, by omega⟩
  have hQodd : Odd Q := ⟨r - 1, by omega⟩
  have hu : Q * 2 ^ 1 = n - 2 := by rw [pow_one, hn]; omega
  obtain hh := half_gap_law_thm n j d Q 1 (by omega) hd hu hQodd bad
  -- the ±1 law: `c * x ∣ 3 * (d - 1) * (d + 1)`, hence `x ∣ (d - 1) * (d + 1)`
  have hx3 : Nat.Coprime 3 x := by
    rw [← hx']
    exact Nat.Prime.coprime_pow_of_not_dvd hp
      (fun h => absurd (Nat.le_of_dvd (by decide : 0 < 3) h) (by omega))
  rw [hn] at hg
  have hn1 : c * x + 1 - 1 = c * x := by omega
  rw [hn1] at hg
  have hxh : x ∣ 3 * ((d - 1) * (d + 1)) := by
    simpa [mul_assoc] using dvd_trans (dvd_mul_left x c) hg
  have hxd : x ∣ (d - 1) * (d + 1) := hx3.symm.dvd_mul_left.mp hxh
  have hdesc : x ∣ (d + 1).descFactorial 3 := by
    rw [descFactorial_three]
    have hx' : x ∣ d * ((d - 1) * (d + 1)) := dvd_mul_of_dvd_right hxd d
    simpa [mul_comm, mul_left_comm, mul_assoc] using hx'
  have hdesc' : p ^ e ∣ (d + 1).descFactorial 3 := by rw [hx']; exact hdesc
  obtain ⟨t, ht, hpt⟩ := prime_pow_dvd_descFactorial hp (by omega : 3 ≤ p) (by omega : 3 ≤ d + 1) he hdesc'
  rw [hx'] at hpt
  have hde : 2 ∣ d := by
    obtain ⟨s, hs⟩ := hev
    omega
  -- integer forms of the two laws and of the data
  have hc1z : (1 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc1
  have hc0 : (0 : ℤ) ≤ (c : ℤ) := by linarith
  have hxz : (24 : ℤ) * (c : ℤ) ^ 2 - 6 * (c : ℤ) + 1 ≤ (x : ℤ) := by
    have hle : 6 * c ≤ 24 * c ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ 6 * c by omega) (show 0 ≤ 4 * c - 1 by omega)]
    have h1 : ((24 * c ^ 2 - 6 * c + 1 : ℕ) : ℤ) ≤ ((x : ℕ) : ℤ) := by exact_mod_cast hx
    rw [Int.natCast_add, Int.natCast_sub hle] at h1
    push_cast at h1
    nlinarith
  have hcx5 : 5 ≤ c * x := by simpa using Nat.mul_le_mul hc1 hx5
  have hcx1 : 1 ≤ c * x := by omega
  have hcx5z : (5 : ℤ) ≤ ((c : ℕ) * (x : ℕ) : ℤ) := by exact_mod_cast hcx5
  have hQ2z : ((c : ℕ) * (x : ℕ) : ℤ) - 1 = 2 * ((Q : ℕ) : ℤ) := by
    have h1 : ((c * x - 1 : ℕ) : ℤ) = ((2 * Q : ℕ) : ℤ) := by exact_mod_cast hQ
    rw [Int.natCast_sub hcx1] at h1
    push_cast at h1 ⊢
    exact h1
  have hQpos : (1 : ℤ) ≤ (Q : ℤ) := by nlinarith
  have hcz : ((3 * d * (d - 2) * (d + 2) : ℕ) : ℤ) = (3 : ℤ) * (((d : ℕ) : ℤ) * (((d : ℕ) : ℤ) ^ 2 - 4)) := by
    zify [show 2 ≤ d by omega]
    ring
  have hhz : ((Q : ℕ) : ℤ) ∣ ((3 * d * (d - 2) * (d + 2) : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hh
  rw [hcz] at hhz
  obtain ⟨k, hk⟩ := hhz
  obtain ⟨hBlt, hBlt'⟩ := row_size_bound (c : ℤ) (x : ℤ) (Q : ℤ) hc1z hxz hQ2z
  clear bad hh hxh hdesc hdesc' hu hQodd hcz hr hn1 hx' hp hp5 he h16 hev hg hQ hcx5 hcx1 hpo
  clear p e r
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with ht0 | ht0 | ht0
  all_goals clear ht
  · -- `x ∣ d + 1`: `d = t' * x - 1` with `t'` odd, `1 ≤ t' ≤ c - 1`
    rw [ht0] at hpt
    obtain ⟨t', ht'⟩ : ∃ t', d + 1 = t' * x := ⟨(d + 1) / x, by simpa using (Nat.div_mul_cancel hpt).symm⟩
    have ht'1 : 1 ≤ t' := by
      by_contra h
      have h0 : t' = 0 := by omega
      rw [h0, zero_mul] at ht'
      omega
    have ht'c : t' + 1 ≤ c := by
      by_contra h
      have hge : c ≤ t' := by omega
      have hle : c * x ≤ d + 1 := by
        calc c * x ≤ t' * x := Nat.mul_le_mul_right x hge
          _ = d + 1 := ht'.symm
      omega
    have hodd : Odd (d + 1) := by
      obtain ⟨s, hs⟩ := hde
      exact ⟨s, by omega⟩
    have ht'odd : Odd t' := odd_of_odd_mul_odd hxodd (by rw [← ht']; exact hodd)
    have hdx : ((d : ℕ) : ℤ) = (t' : ℤ) * (x : ℤ) - 1 := by
      have h1 : ((t' * x : ℕ) : ℤ) = ((d + 1 : ℕ) : ℤ) := by exact_mod_cast ht'.symm
      push_cast at h1 ⊢
      omega
    have hid := odd_c_identity_minus_thm (c : ℤ) (x : ℤ) (t' : ℤ)
    rw [← hdx] at hid
    have hM : ((Q : ℕ) : ℤ) ∣
        (3 : ℤ) * (((t' : ℤ) - 3 * (c : ℤ)) * ((t' : ℤ) - (c : ℤ)) * ((t' : ℤ) + (c : ℤ))) := by
      refine ⟨(c : ℤ) ^ 3 * k - 3 * 2 *
        ((t' : ℤ) ^ 3 * (((c : ℤ) * (x : ℤ)) ^ 2 + (c : ℤ) * (x : ℤ) + 1) -
          3 * (t' : ℤ) ^ 2 * (c : ℤ) * ((c : ℤ) * (x : ℤ) + 1) - (t' : ℤ) * (c : ℤ) ^ 2), ?_⟩
      linear_combination (c : ℤ) ^ 3 * hk - 3 * hid - 3 *
        ((t' : ℤ) ^ 3 * (((c : ℤ) * (x : ℤ)) ^ 2 + (c : ℤ) * (x : ℤ) + 1) -
          3 * (t' : ℤ) ^ 2 * (c : ℤ) * ((c : ℤ) * (x : ℤ) + 1) - (t' : ℤ) * (c : ℤ) ^ 2) * hQ2z
    obtain ⟨k', hk'⟩ := hM
    have ht'1z : (1 : ℤ) ≤ (t' : ℤ) := by exact_mod_cast ht'1
    have ht'cz : (t' : ℤ) ≤ (c : ℤ) - 1 := by
      have h : ((t' : ℤ) + 1) ≤ (c : ℤ) := by exact_mod_cast ht'c
      linarith
    have heq2 : ((t' : ℤ) - 3 * (c : ℤ)) * ((t' : ℤ) - (c : ℤ)) * ((t' : ℤ) + (c : ℤ)) =
        (3 * (c : ℤ) - (t' : ℤ)) * ((c : ℤ) ^ 2 - (t' : ℤ) ^ 2) := by ring
    have hprod : (0 : ℤ) ≤ (c : ℤ) ^ 2 - (t' : ℤ) ^ 2 := by
      have h5 : (0 : ℤ) ≤ ((c : ℤ) - (t' : ℤ)) * ((c : ℤ) + (t' : ℤ)) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hsqp : (0 : ℤ) < (c : ℤ) ^ 2 - (t' : ℤ) ^ 2 := by nlinarith
    have h3p : (0 : ℤ) < 3 * (c : ℤ) - (t' : ℤ) := by nlinarith
    rw [heq2] at hk'
    have hZ0 : (3 : ℤ) * ((3 * (c : ℤ) - (t' : ℤ)) * ((c : ℤ) ^ 2 - (t' : ℤ) ^ 2)) ≠ 0 := by positivity
    have hZabs : |(3 : ℤ) * ((3 * (c : ℤ) - (t' : ℤ)) * ((c : ℤ) ^ 2 - (t' : ℤ) ^ 2))| ≤
        (9 : ℤ) * (c : ℤ) * ((c : ℤ) ^ 2 - 1) := by
      rw [abs_of_nonneg (by positivity :
        (0 : ℤ) ≤ 3 * ((3 * (c : ℤ) - (t' : ℤ)) * ((c : ℤ) ^ 2 - (t' : ℤ) ^ 2)))]
      have hle := bound_minus (c : ℤ) (t' : ℤ) ht'1z ht'cz
      linarith
    exact dvd_abs_bound _ _ k' ((9 : ℤ) * (c : ℤ) * ((c : ℤ) ^ 2 - 1)) (by linarith) hk'.symm hZ0 hZabs hBlt'
  · -- `x ∣ d`: impossible, as in version 0.4.0
    rw [ht0] at hpt
    obtain ⟨b, hb⟩ : ∃ b, d = b + 2 := ⟨d - 2, by omega⟩
    have hdd : x ∣ d := by simpa using hpt
    rw [hb] at hxd hdd
    have hxd' : x ∣ (b + 1) * (b + 3) := by
      simp only [show b + 2 - 1 = b + 1 by omega] at hxd
      exact hxd
    have hdd2 : x ∣ (b + 1) * (b + 3) + 1 := by
      have h : (b + 2) * (b + 2) = (b + 1) * (b + 3) + 1 := by ring
      rw [← h]; exact dvd_mul_of_dvd_right hdd _
    have h1' : x ∣ 1 := by
      have hd := Nat.dvd_sub hdd2 hxd'
      simpa using hd
    have := Nat.le_of_dvd (by decide : 0 < 1) h1'
    omega
  · -- `x ∣ d - 1`: `d = t' * x + 1` with `t'` odd, `1 ≤ t' ≤ c - 2`
    rw [ht0] at hpt
    have hsub : d + 1 - 2 = d - 1 := by omega
    rw [hsub] at hpt
    obtain ⟨t', ht'⟩ : ∃ t', d = t' * x + 1 := by
      refine ⟨(d - 1) / x, ?_⟩
      have h1 : d - 1 = (d - 1) / x * x := (Nat.div_mul_cancel hpt).symm
      have h2 : 1 ≤ d := by omega
      omega
    have ht'le : t' + 1 ≤ c := by
      by_contra h
      have hge : c ≤ t' := by omega
      have hle : c * x ≤ d - 1 := by
        calc c * x ≤ t' * x := Nat.mul_le_mul_right x hge
          _ = d - 1 := by omega
      omega
    have hodd : Odd (d - 1) := by
      obtain ⟨s, hs⟩ := hde
      exact ⟨s - 1, by omega⟩
    have htx : t' * x = d - 1 := by rw [ht']; omega
    have ht'odd : Odd t' := by
      apply odd_of_odd_mul_odd hxodd
      rw [htx]
      exact hodd
    have ht'1 : 1 ≤ t' := by
      obtain ⟨u, hu⟩ := ht'odd
      omega
    have ht'c : t' + 2 ≤ c := by
      obtain ⟨u, hu⟩ := ht'odd
      obtain ⟨v, hv⟩ := hc
      omega
    have hdx : ((d : ℕ) : ℤ) = (t' : ℤ) * (x : ℤ) + 1 := by
      have h1 : ((d : ℕ) : ℤ) = ((t' * x + 1 : ℕ) : ℤ) := by rw [← ht']
      push_cast at h1 ⊢
      omega
    have hid := odd_c_identity_plus_thm (c : ℤ) (x : ℤ) (t' : ℤ)
    rw [← hdx] at hid
    have hM : ((Q : ℕ) : ℤ) ∣
        (3 : ℤ) * (((t' : ℤ) + 3 * (c : ℤ)) * ((t' : ℤ) + (c : ℤ)) * ((t' : ℤ) - (c : ℤ))) := by
      refine ⟨(c : ℤ) ^ 3 * k - 3 * 2 *
        ((t' : ℤ) ^ 3 * (((c : ℤ) * (x : ℤ)) ^ 2 + (c : ℤ) * (x : ℤ) + 1) +
          3 * (t' : ℤ) ^ 2 * (c : ℤ) * ((c : ℤ) * (x : ℤ) + 1) - (t' : ℤ) * (c : ℤ) ^ 2), ?_⟩
      linear_combination (c : ℤ) ^ 3 * hk - 3 * hid - 3 *
        ((t' : ℤ) ^ 3 * (((c : ℤ) * (x : ℤ)) ^ 2 + (c : ℤ) * (x : ℤ) + 1) +
          3 * (t' : ℤ) ^ 2 * (c : ℤ) * ((c : ℤ) * (x : ℤ) + 1) - (t' : ℤ) * (c : ℤ) ^ 2) * hQ2z
    obtain ⟨k', hk'⟩ := hM
    have ht'1z : (1 : ℤ) ≤ (t' : ℤ) := by exact_mod_cast ht'1
    have ht'cz : (t' : ℤ) ≤ (c : ℤ) - 2 := by
      have h : ((t' : ℤ) + 2) ≤ (c : ℤ) := by exact_mod_cast ht'c
      linarith
    have heq2 : ((t' : ℤ) + 3 * (c : ℤ)) * ((t' : ℤ) + (c : ℤ)) * ((t' : ℤ) - (c : ℤ)) =
        -(((t' : ℤ) + 3 * (c : ℤ)) * ((c : ℤ) ^ 2 - (t' : ℤ) ^ 2)) := by ring
    have hprod : (0 : ℤ) ≤ (c : ℤ) ^ 2 - (t' : ℤ) ^ 2 := by
      have h5 : (0 : ℤ) ≤ ((c : ℤ) - (t' : ℤ)) * ((c : ℤ) + (t' : ℤ)) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hsqp : (0 : ℤ) < (c : ℤ) ^ 2 - (t' : ℤ) ^ 2 := by nlinarith
    rw [heq2] at hk'
    have hA : (0 : ℤ) < (t' : ℤ) + 3 * (c : ℤ) := by linarith
    have hZ0 : (3 : ℤ) * -(((t' : ℤ) + 3 * (c : ℤ)) * ((c : ℤ) ^ 2 - (t' : ℤ) ^ 2)) ≠ 0 := by
      have hpos := mul_pos hA hsqp
      exact mul_ne_zero (by decide : (3 : ℤ) ≠ 0) (neg_ne_zero.mpr (ne_of_gt hpos))
    have hZabs : |(3 : ℤ) * -(((t' : ℤ) + 3 * (c : ℤ)) * ((c : ℤ) ^ 2 - (t' : ℤ) ^ 2))| ≤
        (3 : ℤ) * (4 * (c : ℤ) - 2) * ((c : ℤ) ^ 2 - 1) := by
      have hnpos : (3 : ℤ) * -(((t' : ℤ) + 3 * (c : ℤ)) * ((c : ℤ) ^ 2 - (t' : ℤ) ^ 2)) ≤ 0 := by
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ (t' : ℤ) + 3 * (c : ℤ) by linarith) hprod]
      rw [abs_of_nonpos hnpos]
      have hle := bound_plus (c : ℤ) (t' : ℤ) ht'1z ht'cz
      linarith
    exact dvd_abs_bound _ _ k' ((3 : ℤ) * (4 * (c : ℤ) - 2) * ((c : ℤ) ^ 2 - 1)) (by linarith) hk'.symm hZ0
      hZabs hBlt

/-! ## The covered pairs of version 0.5.0 -/

/-- The covered cases of version 0.4.0 (`CoveredR4`) and, on even rows `8 ≤ n`, the pairs whose gap fails the
odd-part law or the half law. -/
def CoveredR5 (n j : ℕ) : Prop :=
  CoveredR4 n j ∨
  (8 ≤ n ∧ 2 ∣ n ∧ ∃ u k : ℕ, u * 2 ^ k = n ∧ Odd u ∧ ¬ u ∣ 3 * (n - 2 * j)) ∨
  (8 ≤ n ∧ 2 ∣ n ∧ ∃ u k : ℕ, u * 2 ^ k = n - 2 ∧ Odd u ∧
    ¬ u ∣ 3 * (n - 2 * j) * (n - 2 * j - 2) * (n - 2 * j + 2))

theorem covered_r5_thm (n j : ℕ) (hj : 3 < j) (hn : j ≤ n / 2) (hc : CoveredR5 n j) : Common n 3 j := by
  rcases hc with h | ⟨h8, he, u, k, hu, hodd, hfail⟩ | ⟨h8, he, u, k, hu, hodd, hfail⟩
  · exact covered_r4_thm n j hj hn h
  · by_contra bad
    obtain ⟨d, hd⟩ : ∃ d, n = 2 * j + d := ⟨n - 2 * j, by omega⟩
    obtain h := odd_part_gap_law_thm n j d u k (by omega) hd hu hodd bad
    have hdj : n - 2 * j = d := by omega
    rw [hdj] at hfail
    exact hfail h
  · by_contra bad
    obtain ⟨d, hd⟩ : ∃ d, n = 2 * j + d := ⟨n - 2 * j, by omega⟩
    obtain h := half_gap_law_thm n j d u k (by omega) hd hu hodd bad
    have hdj : n - 2 * j = d := by omega
    rw [hdj] at hfail
    exact hfail h

end Farm699

end
