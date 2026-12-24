module

public import Uniform
public import Center699
public import Bridge
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.MaxPowDiv
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Tactic

/-!
# New rows at index 3

Three families of rows `n` on which a prime `≥ 3` divides `gcd (n.choose 3) (n.choose j)` for every
`4 ≤ j ≤ n / 2`, obtained from `Uniform.lean`:

* `Farm699.three_power_row_thm` : `n = 3 ^ b + 1` (the prime `3` itself divides the gcd);
* `Farm699.prime_power_row_thm` : `n - 1 = p ^ c` with `p` prime and `n ≥ 10`;
* `Farm699.odd_part_row_thm` : the odd part of `n.choose 3` exceeds `(n / 2).choose 3`, and its
  instance `Farm699.off_sixteen_thm` : `4 ∣ n`, `16 ∤ n`, `n ≥ 8`.

`Farm699.covered_more_thm` adds the last two to the covered cases of `Bridge.lean`.
-/

@[expose] public section

namespace Farm699

/-- `3 ^ b` is odd. -/
theorem odd_three_pow (b : ℕ) : Odd (3 ^ b) := by
  induction b with
  | zero => decide
  | succ b ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨3 * (2 * r + 1) / 2, by omega⟩

/-- **Three-power rows.** If `n = 3 ^ b + 1` with `b ≥ 1`, then `3` divides
`gcd (n.choose 3) (n.choose j)` for every `4 ≤ j ≤ n / 2`. -/
theorem three_power_row_thm (b j : ℕ) (hb : 0 < b) (hj : 4 ≤ j) (hj2 : j ≤ (3 ^ b + 1) / 2) :
    3 ∣ Nat.gcd ((3 ^ b + 1).choose 3) ((3 ^ b + 1).choose j) := by
  have hb1 : 1 < 3 ^ b := Nat.one_lt_pow hb.ne' (by decide)
  have hsplit : 3 ^ b = 3 * 3 ^ (b - 1) := by
    cases b with
    | zero => omega
    | succ b' => rw [Nat.succ_sub_one, pow_succ']
  -- 3 ^ (b - 1) divides C(3 ^ b + 1, 3)
  have hC : 3 ^ (b - 1) ∣ (3 ^ b + 1).choose 3 := by
    obtain ⟨r, hr⟩ := odd_three_pow b
    have h2d : 2 ∣ 3 ^ b + 1 := by
      rw [hr]
      exact ⟨r + 1, by ring⟩
    have hd2 : 2 ∣ (3 ^ b + 1) * 3 ^ b * (3 ^ b - 1) := (dvd_mul_of_dvd_left h2d _).mul_right _
    have hd3 : 3 ^ b ∣ (3 ^ b + 1) * 3 ^ b * (3 ^ b - 1) :=
      (dvd_mul_left (3 ^ b) (3 ^ b + 1)).mul_right (3 ^ b - 1)
    have hcop : Nat.Coprime 2 (3 ^ b) := Nat.Prime.coprime_pow_of_not_dvd Nat.prime_three (by decide)
    have key : 2 * 3 ^ b ∣ (3 ^ b + 1) * 3 ^ b * (3 ^ b - 1) :=
      hcop.mul_dvd_of_dvd_of_dvd hd2 hd3
    have e1 : (3 ^ b + 1) - 1 = 3 ^ b := by omega
    have e2 : (3 ^ b + 1) - 2 = 3 ^ b - 1 := by omega
    have heq : 6 * (3 ^ b + 1).choose 3 = (3 ^ b + 1) * 3 ^ b * (3 ^ b - 1) := by
      rw [eq3, e1, e2]
    have h6 : 6 * 3 ^ (b - 1) = 2 * 3 ^ b := by rw [hsplit]; ring
    apply Nat.dvd_of_mul_dvd_mul_left (show 0 < 6 by decide)
    rw [h6, heq]
    exact key
  by_contra h3
  have hc : Nat.Coprime (3 ^ (b - 1))
      (Nat.gcd ((3 ^ b + 1).choose 3) ((3 ^ b + 1).choose j)) :=
    Nat.coprime_of_dvd (fun q hq hqp hqg => by
      have hq3 : q = 3 := Nat.prime_eq_prime_of_dvd_pow hq Nat.prime_three hqp
      rw [hq3] at hqg
      exact h3 hqg)
  have h2 : 3 ^ (b - 1) ∣ j.choose 3 :=
    coprime_dvd_choose_thm (n := 3 ^ b + 1) (i := 3) (j := j) (u := 3 ^ (b - 1)) (by omega) hC hc
  have h4 : 3 ^ b ∣ j.descFactorial 3 := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, show (3 : ℕ).factorial = 6 by decide, hsplit]
    rw [show (6 : ℕ) = 3 * 2 by decide, Nat.mul_assoc]
    exact Nat.mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right h2 2)
  obtain ⟨t, ht, hpt⟩ := prime_pow_dvd_descFactorial (p := 3) (c := b) (j := j) (i := 3)
    Nat.prime_three le_rfl (by omega) (by omega) h4
  have hlt : j - t < 3 ^ b := by omega
  have h0 : j - t = 0 := Nat.eq_zero_of_dvd_of_lt hpt hlt
  omega

/-- **Prime-power rows at index 3.** If `n - 1 = p ^ c` with `p` prime, `c ≥ 1` and `n ≥ 10`, then
a prime `≥ 3` divides `gcd (n.choose 3) (n.choose j)` for every `4 ≤ j ≤ n / 2`. -/
theorem prime_power_row_thm (n j p c : ℕ) (hn : 10 ≤ n) (hp : p.Prime) (hc : 0 < c)
    (hpm : n - 1 = p ^ c) (hj : 4 ≤ j) (hj2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  rcases Nat.lt_or_ge p 5 with h5 | h5
  · rcases Nat.Prime.eq_two_or_odd' hp with h2 | hodd
    · -- p = 2 : n is odd; n ≥ 30 is an off-four row and n = 17 is decided
      subst h2
      have hc1 : 0 < c := hc
      obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ c by omega)
      have hodd' : ¬ 4 ∣ n := by
        rw [pow_succ'] at hpm
        omega
      by_cases h30 : 30 ≤ n
      · exact offFour_thm n j h30 (by omega) hj2 hodd'
      · have hc3 : 3 < c' + 1 := by
          by_contra h
          have hc' : c' + 1 ≤ 3 := by omega
          have hle : 2 ^ (c' + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (n := 2) (by decide) hc'
          omega
        have hc5 : c' + 1 ≤ 4 := by
          by_contra h
          obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (show 5 ≤ c' + 1 by omega)
          rw [hr, pow_add] at hpm
          have hle : 32 ≤ n - 1 := by
            have hpos : 0 < n - 1 := by omega
            exact Nat.le_of_dvd hpos ⟨2 ^ r, by rw [hpm]; ring⟩
          omega
        have hc4 : c' = 3 := by omega
        subst hc4
        have h17 : n = 17 := by
          norm_num at hpm
          omega
        subst h17
        refine ⟨17, by decide, by decide, Nat.dvd_gcd (by decide) ?_⟩
        interval_cases j <;> decide
    · -- p is odd and below 5, so p = 3
      obtain ⟨r, hr⟩ := hodd
      have hle := Nat.Prime.two_le hp
      have hp3 : p = 3 := by omega
      subst hp3
      have hpos : 1 < 3 ^ c := one_lt_pow (by decide) (by omega)
      have hn3 : n = 3 ^ c + 1 := by omega
      subst hn3
      exact ⟨3, by decide, by decide, three_power_row_thm c j hc hj hj2⟩
  · obtain ⟨q, hq, h3, h4⟩ :=
      prime_power_family_thm n 3 j 1 p c (by omega) hj2 (by omega) hpm hp (by omega) hc
    exact ⟨q, hq, by omega, h4⟩

/-- **Odd-part rows at index 3.** If `u` is odd, `u * 2 ^ k = n.choose 3` and
`(n / 2).choose 3 < u`, then an odd prime divides `gcd (n.choose 3) (n.choose j)` for every
`4 ≤ j ≤ n / 2`. -/
theorem odd_part_row_thm (n j k u : ℕ) (hu : u * 2 ^ k = n.choose 3) (hodd : Odd u)
    (hlt : (n / 2).choose 3 < u) (hj : 4 ≤ j) (hj2 : j ≤ n / 2) :
    ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  refine large_divisor_family_thm n 3 j u 3 (by omega) ⟨2 ^ k, hu.symm⟩ ?_ hlt hj2
  intro q hq hqu
  rcases Nat.Prime.eq_two_or_odd' hq with h2 | hqo
  · subst h2
    obtain ⟨r, hr⟩ := hodd
    rw [hr] at hqu
    omega
  · have hle := Nat.Prime.two_le hq
    have hne : q ≠ 2 := by
      intro h
      subst h
      obtain ⟨r, hr⟩ := hqo
      omega
    omega

/-- **Off-sixteen rows at index 3.** If `n ≥ 8`, `4 ∣ n` and `16 ∤ n`, then a prime `≥ 3` divides
`gcd (n.choose 3) (n.choose j)` for every `4 ≤ j ≤ n / 2`. -/
theorem off_sixteen_thm (n j : ℕ) (hn : 8 ≤ n) (h4 : 4 ∣ n) (h16 : ¬ 16 ∣ n)
    (hj : 4 ≤ j) (hj2 : j ≤ n / 2) :
    ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  obtain ⟨m, hm⟩ : ∃ m, n = 2 * m :=
    ⟨n / 2, (Nat.mul_div_cancel' (dvd_trans (by decide : 2 ∣ 4) h4)).symm⟩
  subst hm
  have hm4 : 4 ≤ m := by omega
  -- C(2m,3) ≥ 8 * C(m,3) + 24
  have key : (2 * m).choose 3 ≥ 8 * m.choose 3 + 24 := by
    obtain ⟨s, hs⟩ : ∃ s, m = s + 4 := ⟨m - 4, by omega⟩
    subst hs
    have e1 := eq3 (2 * (s + 4))
    have e2 := eq3 (s + 4)
    have h1 : 6 * (2 * (s + 4)).choose 3 = 48 * (s + 4).choose 3 + 12 * (s + 4) * (s + 3) := by
      have hA : 2 * (s + 4) - 1 = 2 * s + 7 := by omega
      have hB : 2 * (s + 4) - 2 = 2 * s + 6 := by omega
      have hC : s + 4 - 1 = s + 3 := by omega
      have hD : s + 4 - 2 = s + 2 := by omega
      rw [show (48 : ℕ) * (s + 4).choose 3 = 8 * (6 * (s + 4).choose 3) by ring, e2, e1]
      rw [hA, hB, hC, hD]
      ring
    obtain ⟨P, hP⟩ : ∃ P, (s + 4) * (s + 3) = P := ⟨_, rfl⟩
    rw [mul_assoc, hP] at h1
    have hprod : 12 ≤ P := by
      rw [← hP]
      exact Nat.mul_le_mul (show 4 ≤ s + 4 by omega) (show 3 ≤ s + 3 by omega)
    have hle : 6 * (8 * (s + 4).choose 3 + 24) ≤ 6 * (2 * (s + 4)).choose 3 := by
      have h6 : 6 * (8 * (s + 4).choose 3 + 24) = 48 * (s + 4).choose 3 + 144 := by ring
      omega
    exact Nat.le_of_mul_le_mul_left hle (by decide)
  -- the odd part of C(n,3)
  have hCpos : 0 < (2 * m).choose 3 := Nat.choose_pos (by omega)
  have hu := Nat.not_dvd_divMaxPow (show 1 < 2 by decide) (ne_of_gt hCpos)
  have hprod := Nat.pow_multiplicity_mul_divMaxPow 2 ((2 * m).choose 3)
  have hodd : Odd (Nat.divMaxPow ((2 * m).choose 3) 2) := by
    rcases Nat.even_or_odd (Nat.divMaxPow ((2 * m).choose 3) 2) with he | ho
    · obtain ⟨r, hr⟩ := he
      exact absurd (show 2 ∣ Nat.divMaxPow ((2 * m).choose 3) 2 from ⟨r, by rw [hr]; ring⟩) hu
    · exact ho
  have h16C : ¬ 16 ∣ (2 * m).choose 3 := by
    intro hC16
    have hme : 2 ∣ m := by
      obtain ⟨t, ht⟩ := h4
      omega
    have h96 : 96 ∣ 6 * (2 * m).choose 3 := by
      obtain ⟨d, hd⟩ := hC16
      exact ⟨d, by rw [hd]; ring⟩
    have h32 : (32 : ℕ) ∣ 2 * m * (2 * m - 1) * (2 * m - 2) := by
      rw [← eq3 (2 * m)]
      exact dvd_trans (by decide : 32 ∣ 96) h96
    have hsub : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
    have hsub2 : 2 * m - 2 = 2 * (m - 1) := by omega
    rw [hsub, hsub2] at h32
    have hre : 2 * m * (2 * (m - 1) + 1) * (2 * (m - 1)) =
        (2 * m * 2) * ((2 * (m - 1) + 1) * (m - 1)) := by ring
    rw [hre] at h32
    have hodd : ¬ 2 ∣ 2 * (m - 1) + 1 := by omega
    have hcop0 : Nat.Coprime (2 ^ 5) (2 * (m - 1) + 1) :=
      (Nat.Prime.coprime_pow_of_not_dvd Nat.prime_two hodd).symm
    have hodd1 : ¬ 2 ∣ m - 1 := by omega
    have hcop1 : Nat.Coprime (2 ^ 5) (m - 1) :=
      (Nat.Prime.coprime_pow_of_not_dvd Nat.prime_two hodd1).symm
    have hcop : Nat.Coprime (2 ^ 5) ((2 * (m - 1) + 1) * (m - 1)) := hcop0.mul_right hcop1
    have h5 : (32 : ℕ) = 2 ^ 5 := by decide
    rw [h5] at h32
    have h32' : 2 ^ 5 ∣ 2 * m * 2 := ((Nat.Coprime.dvd_mul_right hcop).mp h32)
    rw [← h5] at h32'
    obtain ⟨s, hs⟩ := h32'
    have hcancel : 2 * (2 * m) = 2 * (16 * s) := by
      linear_combination hs
    exact h16 ⟨s, Nat.eq_of_mul_eq_mul_left (by decide) hcancel⟩
  have hk : multiplicity 2 ((2 * m).choose 3) ≤ 3 := by
    by_contra h
    obtain ⟨r, hr⟩ :=
      Nat.exists_eq_add_of_le' (show 4 ≤ multiplicity 2 ((2 * m).choose 3) by omega)
    have hd : 2 ^ 4 ∣ 2 ^ multiplicity 2 ((2 * m).choose 3) := by
      rw [hr, pow_add]
      exact dvd_mul_left _ _
    have hd' : 2 ^ multiplicity 2 ((2 * m).choose 3) ∣ (2 * m).choose 3 := ⟨_, hprod.symm⟩
    have h16' : 16 ∣ (2 * m).choose 3 := hd.trans hd'
    exact h16C h16'
  have hpow : 2 ^ multiplicity 2 ((2 * m).choose 3) ≤ 8 := by
    calc 2 ^ multiplicity 2 ((2 * m).choose 3) ≤ 2 ^ 3 := Nat.pow_le_pow_right (n := 2) (by decide) hk
      _ = 8 := by decide
  have hP1 : 1 ≤ 2 ^ multiplicity 2 ((2 * m).choose 3) := Nat.one_le_pow _ _ (by decide)
  have hhalf : 2 * m / 2 = m := Nat.mul_div_cancel_left _ (by decide : (0 : ℕ) < 2)
  obtain ⟨w, hw⟩ : ∃ w, Nat.divMaxPow ((2 * m).choose 3) 2 = w := ⟨_, rfl⟩
  rw [hw] at hu hodd hprod
  have h1 : w ≤ (2 * m).choose 3 :=
    le_trans (Nat.le_mul_of_pos_right w hP1) (le_of_eq ((Nat.mul_comm w _).trans hprod))
  have h2 : (2 * m).choose 3 ≤ 8 * w :=
    le_trans (le_of_eq hprod.symm) (Nat.mul_le_mul_right w hpow)
  have hlt : ((2 * m) / 2).choose 3 < w := by
    rw [hhalf]
    omega
  refine odd_part_row_thm (2 * m) j (multiplicity 2 ((2 * m).choose 3))
    (Nat.divMaxPow ((2 * m).choose 3) 2) ?_ ?_ ?_ hj hj2
  · rw [hw]
    exact (Nat.mul_comm w _).trans hprod
  · rw [hw]
    exact hodd
  · rw [hw]
    exact hlt

/-- The covered cases of `Bridge.lean` together with the off-sixteen and prime-power rows. -/
def CoveredMore (n j : ℕ) : Prop :=
  Covered n j ∨ (8 ≤ n ∧ 4 ∣ n ∧ ¬ 16 ∣ n) ∨ (10 ≤ n ∧ IsPrimePow (n - 1))

theorem covered_more_thm (n j : ℕ) (hj : 3 < j) (hn : j ≤ n / 2) (hc : CoveredMore n j) :
    Common n 3 j := by
  rcases hc with h | ⟨a, b, c⟩ | ⟨a, h⟩
  · exact covered_case_thm n j hj hn h
  · exact off_sixteen_thm n j a b c (by omega) hn
  · obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff (n - 1)).mp h
    exact prime_power_row_thm n j p k a hp hk hpk.symm (by omega) hn

end Farm699

end
