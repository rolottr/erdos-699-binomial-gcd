module

public import Center699
public import Bridge
public import I3Families
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic

/-!
# Gap laws at index 3, and two new row families

For a pair `(n, j)` with `n = 2 * j + d`, call `d` the *gap* of the pair.  The three **gap laws** say that
if no prime `≥ 3` divides `gcd (n.choose 3) (n.choose j)`, then the odd part of `n`, the number `n - 1`
(on even rows) and the odd part of `n - 2` divide explicit polynomials in the gap:

* `Farm699.odd_part_gap_law` : if `u * 2 ^ k = n` with `u` odd, then `u ∣ 3 * d`;
* `Farm699.even_gap_law`     : if `n` is even and `8 ≤ n`, then `2 ≤ d` and `n - 1 ∣ 3 * (d - 1) * (d + 1)`;
* `Farm699.half_gap_law`     : if `u * 2 ^ k = n - 2` with `u` odd, then `u ∣ 3 * d * (d - 2) * (d + 2)`.

Each proof is the lemma `extract` of `Center699.lean` applied to the divisor, followed by one polynomial
identity.  Two full-row families follow:

* `Farm699.half_prime_power_row`  : `n = 2 * p ^ e + 2` with `p ≥ 5` prime and `e ≥ 1`;
* `Farm699.three_prime_power_row` : `n = 3 * p ^ e + 1` with `p ≥ 5` prime, `e ≥ 1` and `4 ∣ n`.

On a counterexample of a half prime-power row the half law forces `d ∈ {0, 2}`, and the `±1` law excludes
both (`n - 1 ∣ 3` or `n - 1 ∣ 9`).  On a three prime-power row the `±1` law forces `d ∈ {p ^ e - 1, p ^ e + 1}`,
and the half law excludes both (`(n - 2) / 2 ∣ 64` or `∣ 80`, impossible for an odd number on a row `n ≥ 16`).
`Farm699.covered_r4` collects these rows with `CoveredMore` and the pairs of even rows whose gap fails the
`±1` congruence.  The full conjecture remains open.
-/

@[expose] public section

namespace Farm699

/-- An odd prime does not divide a power of two. -/
theorem odd_prime_not_dvd_two_pow {p : ℕ} (hp : p.Prime) (hpo : Odd p) (k : ℕ) : ¬ p ∣ 2 ^ k := by
  intro h
  have hc : Nat.Coprime p (2 ^ k) := by
    refine Nat.Prime.coprime_pow_of_not_dvd Nat.prime_two ?_
    obtain ⟨r, hr⟩ := hpo; omega
  exact hp.ne_one (hc.eq_one_of_dvd h)

/-- `(a + 1) * a * (a - 1)` as a descending factorial. -/
theorem descFactorial_three (a : ℕ) : (a + 1).descFactorial 3 = (a + 1) * a * (a - 1) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, show (3:ℕ).factorial = 6 by decide, eq3 (a + 1),
    Nat.add_sub_cancel]
  have h : a + 1 - 2 = a - 1 := by omega
  rw [h]

/-- The polynomial identity behind the half law. -/
theorem half_gap_identity (j d : ℤ) :
    3 * d * (d - 2) * (d + 2) + 24 * (j * (j - 1) * (j - 2)) =
      3 * (2 * j + d - 2) * ((2 * j + d - 2) ^ 2 - 3 * (2 * j + d - 2) * d + 3 * d ^ 2 - 4) := by
  ring

/-! ## The three gap laws -/

/-- **Odd-part gap law.** If `u` is the odd part of `n` (`u * 2 ^ k = n`), `n = 2 * j + d` with `4 ≤ j`,
and no prime `≥ 3` divides `gcd (n.choose 3) (n.choose j)`, then `u ∣ 3 * d`. -/
theorem odd_part_gap_law_thm (n j d u k : ℕ) (hj : 4 ≤ j) (hd : n = 2 * j + d)
    (hu : u * 2 ^ k = n) (hodd : Odd u)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    u ∣ 3 * d := by
  have huo : ¬ 2 ∣ u := by
    obtain ⟨r, hr⟩ := hodd; omega
  have hun : u ∣ n := ⟨2 ^ k, hu.symm⟩
  have h6 : u ∣ 6 * n.choose 3 := by
    rw [eq3 n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hun _) _
  have hq : u ∣ 3 * n.choose 3 :=
    (Nat.coprime_two_right.mpr hodd).dvd_mul_left.mp
      (by rw [show 2 * (3 * n.choose 3) = 6 * n.choose 3 by ring]; exact h6)
  obtain ⟨a, ha⟩ : u ∣ 3 * j := extract huo hq (dvd_trans hun (getOne (by omega : 1 ≤ j))) bad
  obtain ⟨b, hb⟩ := hun
  have hpos : 0 < u := by
    have := Nat.odd_iff.mp hodd
    omega
  have c1 : 2 * a * u = 6 * j := by
    calc 2 * a * u = 2 * (u * a) := by ring
      _ = 2 * (3 * j) := by rw [ha]
      _ = 6 * j := by ring
  have c2 : 3 * b * u = 3 * (2 * j + d) := by
    calc 3 * b * u = 3 * (u * b) := by ring
      _ = 3 * n := by rw [← hb]
      _ = 3 * (2 * j + d) := by rw [hd]
  have hle : 2 * a ≤ 3 * b := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    rw [c1, c2]
    omega
  have e1 : u * (3 * b) = 3 * (2 * j + d) := by
    calc u * (3 * b) = 3 * b * u := by ring
      _ = 3 * (2 * j + d) := c2
  have e2 : u * (2 * a) = 6 * j := by
    calc u * (2 * a) = 2 * a * u := by ring
      _ = 6 * j := c1
  refine ⟨3 * b - 2 * a, ?_⟩
  rw [Nat.mul_sub, e1, e2]
  omega

/-- **The ±1 gap law (even rows).** If `n` is even, `8 ≤ n`, `n = 2 * j + d` with `4 ≤ j`, and no prime
`≥ 3` divides `gcd (n.choose 3) (n.choose j)`, then `2 ≤ d` and `n - 1 ∣ 3 * (d - 1) * (d + 1)`. -/
theorem even_gap_law_thm (n j d : ℕ) (hn : 8 ≤ n) (hj : 4 ≤ j) (he : 2 ∣ n)
    (hd : n = 2 * j + d)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    2 ≤ d ∧ (n - 1) ∣ 3 * (d - 1) * (d + 1) := by
  subst hd
  obtain ⟨r, hr⟩ := he
  have hodd : ¬ 2 ∣ 2 * j + d - 1 := by omega
  have hq : 2 * j + d - 1 ∣ 3 * (2 * j + d).choose 3 := by
    refine ⟨r * ((2 * j + d) - 2), ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : (0:ℕ) < 2)
    rw [show 2 * (3 * (2 * j + d).choose 3) = 6 * (2 * j + d).choose 3 by ring, eq3 (2 * j + d), hr]
    ring
  obtain ⟨l, hl⟩ := extract hodd hq (getTwo (by omega : 2 ≤ j)) bad
  have key : (3:ℤ) * (((d:ℕ):ℤ) ^ 2 - 1) =
      ((2 * j + d:ℤ) - 1) * (4 * (l:ℕ) - 3 * ((2 * j + d:ℤ) - 1 - 2 * (d:ℕ))) := by
    zify [show 1 ≤ j by omega, show 1 ≤ 2 * j + d by omega] at hl
    linear_combination 4 * hl
  have hde : 2 ∣ d := by omega
  have hd2 : 2 ≤ d := by
    by_contra h
    have hd1 : d = 0 ∨ d = 1 := by omega
    rcases hd1 with h0 | h1
    · subst h0
      have h0' : ((2 * j + 0:ℤ) - 1) ∣ (3:ℤ) * (((0:ℕ):ℤ) ^ 2 - 1) := by
        rw [key]; exact dvd_mul_right _ _
      norm_num at h0'
      have hle : 2 * j - 1 ≤ 3 :=
        Nat.le_of_dvd (by decide : 0 < 3)
          (Int.natCast_dvd_natCast.mp
            (by rw [Int.natCast_sub (show 1 ≤ 2 * j by omega)]; exact h0'))
      omega
    · rw [h1] at hde; exact absurd hde (by decide)
  refine ⟨hd2, ?_⟩
  have hz : ((2 * j + d - 1 : ℕ) : ℤ) ∣ ((3 * (d - 1) * (d + 1) : ℕ) : ℤ) := by
    have hcast : ((3 * (d - 1) * (d + 1) : ℕ) : ℤ) = (3:ℤ) * (((d:ℕ):ℤ) ^ 2 - 1) := by
      rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_sub (by omega : 1 ≤ d)]
      push_cast
      ring
    rw [hcast, key]
    have hc : ((2 * j + d - 1 : ℕ) : ℤ) = ((2 * j + d:ℤ)) - 1 := by
      have h := Int.natCast_sub (show 1 ≤ 2 * j + d by omega)
      push_cast at h
      exact h
    rw [hc]
    exact dvd_mul_of_dvd_left (dvd_refl _) _
  exact Int.natCast_dvd_natCast.mp hz

/-- **Half gap law.** If `u` is the odd part of `n - 2` (`u * 2 ^ k = n - 2`), `n = 2 * j + d` with
`4 ≤ j`, and no prime `≥ 3` divides `gcd (n.choose 3) (n.choose j)`, then `u ∣ 3 * d * (d - 2) * (d + 2)`. -/
theorem half_gap_law_thm (n j d u k : ℕ) (hj : 4 ≤ j) (hd : n = 2 * j + d)
    (hu : u * 2 ^ k = n - 2) (hodd : Odd u)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    u ∣ 3 * d * (d - 2) * (d + 2) := by
  subst hd
  have huo : ¬ 2 ∣ u := by
    obtain ⟨r, hr⟩ := hodd; omega
  have hun : u ∣ (2 * j + d) - 2 := ⟨2 ^ k, hu.symm⟩
  have h6 : u ∣ 6 * (2 * j + d).choose 3 := by
    rw [eq3 (2 * j + d)]
    have hx : u ∣ (2 * j + d) * (((2 * j + d) - 1) * ((2 * j + d) - 2)) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hun _) _
    simpa [mul_assoc] using hx
  have hq : u ∣ 3 * (2 * j + d).choose 3 :=
    (Nat.coprime_two_right.mpr hodd).dvd_mul_left.mp
      (by rw [show 2 * (3 * (2 * j + d).choose 3) = 6 * (2 * j + d).choose 3 by ring]; exact h6)
  obtain ⟨l, hl⟩ := extract huo hq (getThree (by omega : 3 ≤ j) hq) bad
  rcases Nat.lt_or_ge d 2 with hd2 | hd2
  · have hz : d - 2 = 0 := by omega
    rw [hz]
    simp
  · have hz : ((u:ℕ):ℤ) ∣ 3 * ((d:ℕ):ℤ) * (((d:ℕ):ℤ) - 2) * (((d:ℕ):ℤ) + 2) := by
      have hN : ((u:ℕ):ℤ) ∣ 2 * ((j:ℕ):ℤ) + ((d:ℕ):ℤ) - 2 := by
        have h := Int.natCast_dvd_natCast.mpr hun
        rw [Int.natCast_sub (show 2 ≤ 2 * j + d by omega)] at h
        push_cast at h
        exact h
      have hl' : (3:ℤ) * (((j:ℕ):ℤ) * (((j:ℕ):ℤ) - 1) * (((j:ℕ):ℤ) - 2)) = ((u:ℕ):ℤ) * l := by
        have h : ((3 * (j * (j - 1) * (j - 2)) : ℕ) : ℤ) = ((u * l : ℕ) : ℤ) := by
          rw [hl]
        push_cast at h
        rw [Int.natCast_sub (show 1 ≤ j by omega), Int.natCast_sub (show 2 ≤ j by omega)] at h
        push_cast at h
        exact_mod_cast h
      have hid := half_gap_identity ((j:ℕ):ℤ) ((d:ℕ):ℤ)
      have hA : ((u:ℕ):ℤ) ∣ 3 * (2 * ((j:ℕ):ℤ) + ((d:ℕ):ℤ) - 2) *
          ((2 * ((j:ℕ):ℤ) + ((d:ℕ):ℤ) - 2) ^ 2 - 3 * (2 * ((j:ℕ):ℤ) + ((d:ℕ):ℤ) - 2) * ((d:ℕ):ℤ) +
            3 * ((d:ℕ):ℤ) ^ 2 - 4) :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hN 3) _
      have hB : ((u:ℕ):ℤ) ∣ 24 * (((j:ℕ):ℤ) * (((j:ℕ):ℤ) - 1) * (((j:ℕ):ℤ) - 2)) := by
        have e : 24 * (((j:ℕ):ℤ) * (((j:ℕ):ℤ) - 1) * (((j:ℕ):ℤ) - 2)) =
            8 * (3 * (((j:ℕ):ℤ) * (((j:ℕ):ℤ) - 1) * (((j:ℕ):ℤ) - 2))) := by ring
        rw [e, hl']
        exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
      have hI : 3 * ((d:ℕ):ℤ) * (((d:ℕ):ℤ) - 2) * (((d:ℕ):ℤ) + 2) =
          3 * (2 * ((j:ℕ):ℤ) + ((d:ℕ):ℤ) - 2) *
            ((2 * ((j:ℕ):ℤ) + ((d:ℕ):ℤ) - 2) ^ 2 - 3 * (2 * ((j:ℕ):ℤ) + ((d:ℕ):ℤ) - 2) * ((d:ℕ):ℤ) +
              3 * ((d:ℕ):ℤ) ^ 2 - 4) -
          24 * (((j:ℕ):ℤ) * (((j:ℕ):ℤ) - 1) * (((j:ℕ):ℤ) - 2)) := by
        linear_combination hid
      rw [hI]
      exact Int.dvd_sub hA hB
    rw [← Int.natCast_dvd_natCast, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
      Int.natCast_sub (show 2 ≤ d by omega)]
    push_cast
    exact hz

/-! ## Two new row families -/

/-- **Half prime-power rows.** If `n = 2 * p ^ e + 2` with `p` a prime `≥ 5`, `e ≥ 1` and `16 ≤ n`, then
a prime `≥ 3` divides `gcd (n.choose 3) (n.choose j)` for every `4 ≤ j ≤ n / 2`. -/
theorem half_prime_power_row_thm (n j p e : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (he : 0 < e)
    (hn : n = 2 * p ^ e + 2) (h16 : 16 ≤ n) (hj : 4 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  by_contra bad
  rcases Nat.Prime.eq_two_or_odd' hp with h2p | hpo
  · omega
  generalize hx : p ^ e = x at hn
  have hx5 : 5 ≤ x := by
    rw [← hx]
    calc 5 ≤ p := by omega
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) (by omega)
  have hxodd : Odd x := by
    rw [← hx]; exact (Nat.odd_pow_iff (he.ne')).mpr hpo
  have hev : 2 ∣ n := ⟨x + 1, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, n = 2 * j + d := ⟨n - 2 * j, by omega⟩
  have hbd : d ≤ 2 * x - 6 := by omega
  obtain ⟨hd2, hg⟩ := even_gap_law_thm n j d (by omega) (by omega) hev hd bad
  have hu : x * 2 ^ 1 = n - 2 := by rw [hn, pow_one, Nat.add_sub_cancel]; ring
  obtain hh := half_gap_law_thm n j d x 1 (by omega) hd hu hxodd bad
  have hc3 : Nat.Coprime 3 x := by
    rw [← hx]; exact Nat.Prime.coprime_pow_of_not_dvd hp (fun h => absurd (Nat.le_of_dvd (by decide : 0 < 3) h) (by omega))
  have hpow : x ∣ d * (d - 2) * (d + 2) := hc3.symm.dvd_mul_left.mp (by simpa [mul_assoc] using hh)
  have hde : 2 ∣ d := by
    obtain ⟨s, hs⟩ := hev; omega
  obtain ⟨d', hd'⟩ := hde
  subst hd'
  have hX : 2 * d' * (2 * d' - 2) * (2 * d' + 2) = 8 * ((d' + 1).descFactorial 3) := by
    rw [descFactorial_three, show 2 * d' - 2 = 2 * (d' - 1) by omega,
      show 2 * d' + 2 = 2 * (d' + 1) by omega]
    ring
  rw [hX] at hpow
  have hc8 : Nat.Coprime x 8 := by
    rw [← hx]; exact (Nat.Prime.coprime_pow_of_not_dvd hp (odd_prime_not_dvd_two_pow hp hpo 3)).symm
  have hdesc : x ∣ (d' + 1).descFactorial 3 := hc8.dvd_mul_left.mp hpow
  have hd'2 : 2 ≤ d' := by
    by_contra h
    have hd1 : d' = 1 := by omega
    rw [hd1] at hg
    have h9 : n - 1 ∣ 9 := by simpa using hg
    have := Nat.le_of_dvd (by decide : 0 < 9) h9
    omega
  have hdesc' : p ^ e ∣ (d' + 1).descFactorial 3 := by rw [hx]; exact hdesc
  obtain ⟨t, ht, hpt⟩ := prime_pow_dvd_descFactorial hp (by omega : 3 ≤ p) (by omega : 3 ≤ d' + 1) he hdesc'
  rw [hx] at hpt
  have hlt : d' + 1 - t < x := by omega
  have h0 : d' + 1 - t = 0 := Nat.eq_zero_of_dvd_of_lt hpt hlt
  omega

/-- The polynomial identity excluding `d = p ^ e - 1` on a three prime-power row. -/
theorem three_gap_identity_minus (x t : ℤ) (h2t : 2 * t = 3 * x - 1) :
    27 * (x - 1) * (x - 3) * (x + 1) = 2 * t * (9 * x ^ 2 - 24 * x - 17) + 64 := by
  linear_combination -(9 * x ^ 2 - 24 * x - 17) * h2t

/-- The polynomial identity excluding `d = p ^ e + 1` on a three prime-power row. -/
theorem three_gap_identity_plus (x t : ℤ) (h2t : 2 * t = 3 * x - 1) :
    27 * (x + 1) * (x + 3) * (x - 1) = 2 * t * (9 * x ^ 2 + 30 * x + 1) - 80 := by
  linear_combination -(9 * x ^ 2 + 30 * x + 1) * h2t

/-- **Three prime-power rows.** If `n = 3 * p ^ e + 1` with `p` a prime `≥ 5`, `e ≥ 1`, `4 ∣ n` and
`16 ≤ n`, then a prime `≥ 3` divides `gcd (n.choose 3) (n.choose j)` for every `4 ≤ j ≤ n / 2`. -/
theorem three_prime_power_row_thm (n j p e : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (he : 0 < e)
    (hn : n = 3 * p ^ e + 1) (h4 : 4 ∣ n) (h16 : 16 ≤ n) (hj : 4 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  by_contra bad
  rcases Nat.Prime.eq_two_or_odd' hp with h2p | hpo
  · omega
  generalize hx : p ^ e = x at hn
  have hx5 : 5 ≤ x := by
    rw [← hx]
    calc 5 ≤ p := by omega
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) (by omega)
  have hxodd : Odd x := by
    rw [← hx]; exact (Nat.odd_pow_iff (he.ne')).mpr hpo
  have hev : 2 ∣ n := dvd_trans (by decide) h4
  obtain ⟨d, hd⟩ : ∃ d, n = 2 * j + d := ⟨n - 2 * j, by omega⟩
  obtain ⟨hd2, hg⟩ := even_gap_law_thm n j d (by omega) (by omega) hev hd bad
  have hde : 2 ∣ d := by
    obtain ⟨s, hs⟩ := hev; omega
  have hn1 : n - 1 = 3 * x := by rw [hn, Nat.add_sub_cancel]
  have hxd : x ∣ (d - 1) * (d + 1) :=
    Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) (by rw [← hn1]; simpa [mul_assoc] using hg)
  have hdesc : x ∣ (d + 1).descFactorial 3 := by
    rw [descFactorial_three]
    have hx' : x ∣ d * ((d - 1) * (d + 1)) := dvd_mul_of_dvd_right hxd d
    simpa [mul_comm, mul_left_comm, mul_assoc] using hx'
  have hdesc' : p ^ e ∣ (d + 1).descFactorial 3 := by rw [hx]; exact hdesc
  obtain ⟨t, ht, hpt⟩ := prime_pow_dvd_descFactorial hp (by omega : 3 ≤ p) (by omega : 3 ≤ d + 1) he hdesc'
  rw [hx] at hpt
  have hne1 : t ≠ 1 := by
    intro h1
    rw [h1] at hpt
    have hdd : x ∣ d := by simpa using hpt
    obtain ⟨b, hb⟩ : ∃ b, d = b + 2 := ⟨d - 2, by omega⟩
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
  have hdxe : d = x - 1 ∨ d = x + 1 := by
    interval_cases t
    · obtain ⟨c, hc⟩ := hpt
      have hc' : d + 1 = x * c := by simpa using hc
      have hc3 : c ≤ 3 := by
        by_contra h
        have hle : x * 4 ≤ d + 1 := by rw [hc']; exact Nat.mul_le_mul_left _ (by omega)
        omega
      obtain ⟨s, hs⟩ := hde
      obtain ⟨r, hr⟩ := hxodd
      interval_cases c <;> omega
    · exact absurd rfl hne1
    · obtain ⟨c, hc⟩ := hpt
      have hc' : d - 1 = x * c := by
        simp only [show d + 1 - 2 = d - 1 by omega] at hc
        exact hc
      have hc2 : c ≤ 2 := by
        by_contra h
        have hle : x * 3 ≤ d - 1 := by rw [hc']; exact Nat.mul_le_mul_left _ (by omega)
        omega
      obtain ⟨s, hs⟩ := hde
      obtain ⟨r, hr⟩ := hxodd
      interval_cases c <;> omega
  obtain ⟨s, hs⟩ := hev
  obtain ⟨t', ht'⟩ : 2 ∣ n - 2 := ⟨s - 1, by omega⟩
  have htodd : Odd t' := by
    obtain ⟨q, hq⟩ := h4
    rw [Nat.odd_iff]
    omega
  have hu : t' * 2 ^ 1 = n - 2 := by rw [pow_one, ht']; ring
  obtain hh := half_gap_law_thm n j d t' 1 (by omega) hd hu htodd bad
  have hn2t : 3 * x - 1 = 2 * t' := by omega
  rcases hdxe with hdx | hdx
  · rw [hdx] at hh
    simp only [show x - 1 + 2 = x + 1 by omega, show x - 1 - 2 = x - 3 by omega] at hh
    have h9 : t' ∣ 27 * (x - 1) * (x - 3) * (x + 1) := by
      have hx' := dvd_mul_of_dvd_left hh 9
      have e : 27 * (x - 1) * (x - 3) * (x + 1) = (3 * (x - 1) * (x - 3) * (x + 1)) * 9 := by ring
      rw [e]; exact hx'
    have hz : ((t':ℕ):ℤ) ∣ (64:ℤ) := by
      have hI := three_gap_identity_minus ((x:ℕ):ℤ) ((t':ℕ):ℤ) (by omega)
      have h9z : ((t':ℕ):ℤ) ∣ ((27 * (x - 1) * (x - 3) * (x + 1) : ℕ) : ℤ) := by
        exact_mod_cast h9
      have hcast : ((27 * (x - 1) * (x - 3) * (x + 1) : ℕ) : ℤ) =
          27 * (((x:ℕ):ℤ) - 1) * (((x:ℕ):ℤ) - 3) * (((x:ℕ):ℤ) + 1) := by
        rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_sub (by omega : 1 ≤ x),
          Int.natCast_sub (by omega : 3 ≤ x)]
        push_cast
        ring
      rw [hcast] at h9z
      have h2tz : ((t':ℕ):ℤ) ∣ 2 * ((t':ℕ):ℤ) * (9 * ((x:ℕ):ℤ) ^ 2 - 24 * ((x:ℕ):ℤ) - 17) :=
        dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      have hsub := Int.dvd_sub h9z h2tz
      rw [hI] at hsub
      simpa using hsub
    have ht2 : t' ∣ 2 ^ 6 := Int.natCast_dvd_natCast.mp hz
    have h1' : t' = 1 := (Nat.coprime_two_right.mpr htodd).pow_right 6 |>.eq_one_of_dvd ht2
    omega
  · rw [hdx] at hh
    simp only [show x + 1 - 2 = x - 1 by omega, show x + 1 + 2 = x + 3 by omega] at hh
    have h9 : t' ∣ 27 * (x + 1) * (x + 3) * (x - 1) := by
      have hx' := dvd_mul_of_dvd_left hh 9
      have e : 27 * (x + 1) * (x + 3) * (x - 1) = (3 * (x + 1) * (x - 1) * (x + 3)) * 9 := by ring
      rw [e]; exact hx'
    have hz : ((t':ℕ):ℤ) ∣ (80:ℤ) := by
      have hI := three_gap_identity_plus ((x:ℕ):ℤ) ((t':ℕ):ℤ) (by omega)
      have h9z : ((t':ℕ):ℤ) ∣ ((27 * (x + 1) * (x + 3) * (x - 1) : ℕ) : ℤ) := by
        exact_mod_cast h9
      have hcast : ((27 * (x + 1) * (x + 3) * (x - 1) : ℕ) : ℤ) =
          27 * (((x:ℕ):ℤ) + 1) * (((x:ℕ):ℤ) + 3) * (((x:ℕ):ℤ) - 1) := by
        rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_sub (by omega : 1 ≤ x)]
        push_cast
        ring
      rw [hcast] at h9z
      have h2tz : ((t':ℕ):ℤ) ∣ 2 * ((t':ℕ):ℤ) * (9 * ((x:ℕ):ℤ) ^ 2 + 30 * ((x:ℕ):ℤ) + 1) :=
        dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      have hsub := Int.dvd_sub h9z h2tz
      rw [hI] at hsub
      simpa using hsub
    have ht80 : t' ∣ 5 * 2 ^ 4 := Int.natCast_dvd_natCast.mp hz
    have ht5 : t' ∣ 5 := ((Nat.coprime_two_right.mpr htodd).pow_right 4).dvd_mul_right.mp ht80
    have := Nat.le_of_dvd (by decide : 0 < 5) ht5
    omega

/-! ## The covered pairs of version 0.4.0 -/

/-- The rows `n = 2 * p ^ e + 2` with `p ≥ 5` prime and `e ≥ 1`. -/
def HalfPrimePowerRow (n : ℕ) : Prop :=
  ∃ p e : ℕ, 5 ≤ p ∧ p.Prime ∧ 0 < e ∧ n = 2 * p ^ e + 2

/-- The rows `n = 3 * p ^ e + 1` with `p ≥ 5` prime, `e ≥ 1` and `4 ∣ n`. -/
def ThreePrimePowerRow (n : ℕ) : Prop :=
  ∃ p e : ℕ, 5 ≤ p ∧ p.Prime ∧ 0 < e ∧ n = 3 * p ^ e + 1 ∧ 4 ∣ n

/-- The covered cases of `I3Families.lean` (`CoveredMore`), the half prime-power and three prime-power rows
with `16 ≤ n`, and the pairs of even rows (`8 ≤ n`) whose gap fails the `±1` congruence. -/
def CoveredR4 (n j : ℕ) : Prop :=
  CoveredMore n j ∨ (16 ≤ n ∧ (HalfPrimePowerRow n ∨ ThreePrimePowerRow n)) ∨
  (8 ≤ n ∧ 2 ∣ n ∧ ¬ (n - 1) ∣ 3 * (n - 2 * j - 1) * (n - 2 * j + 1))

theorem covered_r4_thm (n j : ℕ) (hj : 3 < j) (hn : j ≤ n / 2) (hc : CoveredR4 n j) : Common n 3 j := by
  rcases hc with h | ⟨h16, h⟩ | ⟨h8, he, hg⟩
  · exact covered_more_thm n j hj hn h
  · rcases h with ⟨p, e, hp5, hp, he, hn'⟩ | ⟨p, e, hp5, hp, he, hn', h4⟩
    · exact half_prime_power_row_thm n j p e hp hp5 he hn' h16 (by omega) hn
    · exact three_prime_power_row_thm n j p e hp hp5 he hn' h4 h16 (by omega) hn
  · by_contra bad
    obtain ⟨d, hd⟩ : ∃ d, n = 2 * j + d := ⟨n - 2 * j, by omega⟩
    obtain ⟨_, hg'⟩ := even_gap_law_thm n j d h8 (by omega) he hd bad
    have hdj : n - 2 * j = d := by rw [hd]; omega
    rw [hdj] at hg
    exact hg hg'

end Farm699

end
