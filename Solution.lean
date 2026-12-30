module

public import Bridge
public import I3Families
public import Uniform
public import GapLaws
public import RowFamilies
public import UniformGap
public import RoughRows

/-!
# Solution: Erdős Problem #699 — covered families at index $i = 3$, uniform families for every index, and exact upstream reductions

Proves the fifty-eight theorems stated in `Challenge.lean`. Each proof applies a backing theorem of
the project to its arguments: `family_thm`, `familyThree_thm` and `familyAll_thm` (`Family699.lean`),
`center_thm`, `offFour_thm` and `centerAll_thm` (`Center699.lean`), `split_thm` (`Witnesses.lean`),
`goal_bridge_thm`, `covered_case_thm`, `exact_reduction_thm` and `variant_reduction_thm`
(`Bridge.lean`), `shape_dvd_thm`, `coprime_dvd_choose_thm`, `large_divisor_family_thm`,
`strict_large_divisor_thm`, `prime_power_family_thm`, `lucas_witness_thm`, `radical_family_thm` and
`squarefree_family_thm` (`Uniform.lean`), `three_power_row_thm`, `prime_power_row_thm`,
`odd_part_row_thm`, `off_sixteen_thm` and `covered_more_thm` (`I3Families.lean`), and
`odd_part_gap_law_thm`, `even_gap_law_thm`, `half_gap_law_thm`, `half_prime_power_row_thm`,
`three_prime_power_row_thm` and `covered_r4_thm` (`GapLaws.lean`), and `half_c_identity_thm`,
`odd_c_identity_plus_thm`, `odd_c_identity_minus_thm`, `half_odd_multiple_prime_power_row_thm`,
`odd_multiple_prime_power_row_thm` and `covered_r5_thm` (`RowFamilies.lean`), and `uniform_gap_law_thm`,
`uniform_shift_gap_law_thm`, `covered_uniform_thm`, `i4_gap_law_zero_thm`, `i4_gap_law_one_thm`,
`i4_gap_law_two_thm`, `i4_gap_law_three_thm`, `covered_i4_thm`, `i4_half_prime_power_row_thm`,
`even_multiple_prime_power_row_thm`, `i4_three_prime_power_row_thm`, `covered_r6_thm` and
`covered_i4_r6_thm` (`UniformGap.lean`), and `lucas_witness_self_thm`, `large_divisor_successor_row_thm`,
`large_odd_divisor_row_thm`, `large_odd_divisor_row_of_bound_thm`, `i5_half_prime_power_row_thm`,
`i5_half_power_midpoint_thm`, `covered_r7_thm`, `covered_i4_r7_thm` and `covered_i5_r7_thm`
(`RoughRows.lean`), over the
definitions `Original` and `Large` (`Pinned.lean`), `Goal` and `Region` (`Witnesses.lean`),
`Covered`, `Common`, `Remainder` and `HighRemainder` (`Bridge.lean`), `CoveredMore`
(`I3Families.lean`) and `HalfPrimePowerRow`, `ThreePrimePowerRow` and `CoveredR4` (`GapLaws.lean`), `CoveredR5`
(`RowFamilies.lean`), and `CoveredU`, `CoveredI4`, `EvenMultiplePrimePowerRow`, `CoveredR6`,
`HalfPrimePowerRowI4`, `ThreePrimePowerRowI4` and `CoveredI4R6` (`UniformGap.lean`), and `LargeDivisorSuccessorRow`,
`LargeOddDivisorRow`, `HalfPrimePowerRowI5`, `CoveredR7`, `CoveredI4R7` and `CoveredI5R7` (`RoughRows.lean`). The
statements are the same as in `Challenge.lean`, and the definitions they mention are those of the
files whose text `Challenge.lean` copies. There is no `sorry`, `admit` or `native_decide` in this
file or in anything it imports, and the fifty-eight theorems depend only on `propext`,
`Classical.choice` and `Quot.sound` (`scripts/lean_gate.py` checks this out of band).
-/

@[expose] public section

namespace Farm699

/-- Proved from `family_thm` (`Family699.lean`); the statement is that of `Challenge.lean`. -/
theorem family (n j x : ℕ) (hx : 2 ≤ x)
    (hn : 8*n + 9*(3*x+1) = (3*x+1)^3 + 16)
    (hj : 24*j = (3*x+1)*(3*x)*(3*x+6)) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) :=
  family_thm n j x hx hn hj

/-- Proved from `familyThree_thm` (`Family699.lean`); the statement is that of `Challenge.lean`. -/
theorem familyThree (n j x : ℕ) (hn0 : 3 ≤ n) (hj0 : 3 ≤ j)
    (hn : 8*(n-2) = (3*x+3)*(3*x)*(3*x+6))
    (hj : 24*j = (3*x+3)*(3*x+2)*(3*x+8)) :
    3 ∣ Nat.gcd (n.choose 3) (n.choose j) :=
  familyThree_thm n j x hn0 hj0 hn hj

/-- Proved from `familyAll_thm` (`Family699.lean`); the statement is that of `Challenge.lean`. -/
theorem familyAll (n j t : ℕ) (ht : 7 ≤ t) (hj0 : 3 < j) (hn0 : j ≤ n/2)
    (hn : 8*n + 9*t = t^3 + 16)
    (hj : 24*j = t*(t-1)*(t+5)) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) :=
  familyAll_thm n j t ht hj0 hn0 hn hj

/-- Proved from `center_thm` (`Center699.lean`); the statement is that of `Challenge.lean`. -/
theorem center (n j : ℕ) (hn : 1000002 ≤ n) (hj : 3 < j) (h2 : j ≤ n/2)
    (h4 : 4 ∣ n) (gap : 10000*(n-2*j)^6 ≤ n^5) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) :=
  center_thm n j hn hj h2 h4 gap

/-- Proved from `offFour_thm` (`Center699.lean`); the statement is that of `Challenge.lean`. -/
theorem offFour (n j : ℕ) (hn : 30 ≤ n) (hj : 3 < j) (h2 : j ≤ n/2)
    (h4 : ¬4 ∣ n) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) :=
  offFour_thm n j hn hj h2 h4

/-- Proved from `centerAll_thm` (`Center699.lean`); the statement is that of `Challenge.lean`. -/
theorem centerAll (n j : ℕ) (hn : 1000002 ≤ n) (hj : 3 < j) (h2 : j ≤ n/2)
    (gap : 10000*(n-2*j)^6 ≤ n^5) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) :=
  centerAll_thm n j hn hj h2 gap

/-- Proved from `split_thm` (`Witnesses.lean`); the statement is that of `Challenge.lean`. -/
theorem split (lo : Region (fun n j => n ≤ j^2)) (hi : Region (fun n j => j^2 < n)) :
    ∀ n i j : ℕ,
      1 ≤ i →
      i < j →
      j ≤ n / 2 →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) :=
  split_thm lo hi

/-- Proved from `goal_bridge_thm` (`Bridge.lean`); the statement is that of `Challenge.lean`. -/
theorem goal_bridge (n i j : ℕ) : Goal n i j ↔ Common n i j :=
  goal_bridge_thm n i j

/-- Proved from `covered_case_thm` (`Bridge.lean`); the statement is that of `Challenge.lean`. -/
theorem covered_case (n j : ℕ) (hj : 3 < j) (hn : j ≤ n / 2)
    (hc : Covered n j) : Common n 3 j :=
  covered_case_thm n j hj hn hc

/-- Proved from `exact_reduction_thm` (`Bridge.lean`); the statement is that of `Challenge.lean`. -/
theorem exact_reduction : Original ↔ Large ∧ Remainder :=
  exact_reduction_thm

/-- Proved from `variant_reduction_thm` (`Bridge.lean`); the statement is that of `Challenge.lean`. -/
theorem variant_reduction : Large ↔ HighRemainder :=
  variant_reduction_thm

/-- Proved from `shape_dvd_thm` (`Uniform.lean`); the statement is that of `Challenge.lean`. -/
theorem shape_dvd (n i j : ℕ) (hij : i ≤ j) : n.choose i ∣ n.choose j * j.choose i :=
  shape_dvd_thm n i j hij

/-- Proved from `coprime_dvd_choose_thm` (`Uniform.lean`); the statement is that of `Challenge.lean`. -/
theorem coprime_dvd_choose {n i j u : ℕ} (hij : i ≤ j) (hu : u ∣ n.choose i)
    (hc : Nat.Coprime u (Nat.gcd (n.choose i) (n.choose j))) : u ∣ j.choose i :=
  coprime_dvd_choose_thm hij hu hc

/-- Proved from `large_divisor_family_thm` (`Uniform.lean`); the statement is that of `Challenge.lean`. -/
theorem large_divisor_family (n i j u ℓ : ℕ) (hij : i ≤ j) (hu : u ∣ n.choose i)
    (hpr : ∀ q, Nat.Prime q → q ∣ u → ℓ ≤ q) (hlt : (n / 2).choose i < u) (hj : j ≤ n / 2) :
    ∃ p : ℕ, Nat.Prime p ∧ ℓ ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  large_divisor_family_thm n i j u ℓ hij hu hpr hlt hj

/-- Proved from `strict_large_divisor_thm` (`Uniform.lean`); the statement is that of `Challenge.lean`. -/
theorem strict_large_divisor (n i j u : ℕ) (hij : i ≤ j) (hu : u ∣ n.choose i)
    (hpr : ∀ q, Nat.Prime q → q ∣ u → i < q) (hlt : (n / 2).choose i < u) (hj : j ≤ n / 2) :
    ∃ p : ℕ, Nat.Prime p ∧ i < p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  strict_large_divisor_thm n i j u hij hu hpr hlt hj

/-- Proved from `prime_power_family_thm` (`Uniform.lean`); the statement is that of `Challenge.lean`. -/
theorem prime_power_family (n i j k p c : ℕ) (hij : i < j) (hj : j ≤ n / 2)
    (hk : k < i) (hpn : n - k = p ^ c) (hp : p.Prime) (hip : i < p) (hc : 0 < c) :
    ∃ q : ℕ, q.Prime ∧ i < q ∧ q ∣ Nat.gcd (n.choose i) (n.choose j) :=
  prime_power_family_thm n i j k p c hij hj hk hpn hp hip hc

/-- Proved from `lucas_witness_thm` (`Uniform.lean`); the statement is that of `Challenge.lean`. -/
theorem lucas_witness (n i j k p : ℕ) (hp : p.Prime) (hip : i < p) (hk : k < i)
    (hn : n % p = k) (hj : k < j % p) : p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  lucas_witness_thm n i j k p hp hip hk hn hj

/-- Proved from `radical_family_thm` (`Uniform.lean`); the statement is that of `Challenge.lean`. -/
theorem radical_family (n i j m : ℕ) (hi : 1 ≤ i) (hij : i < j)
    (hm : Squarefree m) (hmn : m ∣ n) (hpr : ∀ q, Nat.Prime q → q ∣ m → i < q)
    (hjm : j < m) : ∃ p : ℕ, Nat.Prime p ∧ i < p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  radical_family_thm n i j m hi hij hm hmn hpr hjm

/-- Proved from `squarefree_family_thm` (`Uniform.lean`); the statement is that of `Challenge.lean`. -/
theorem squarefree_family (n i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n / 2)
    (hsq : Squarefree n) (hpr : ∀ q, Nat.Prime q → q ∣ n → i < q) :
    ∃ p : ℕ, Nat.Prime p ∧ i < p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  squarefree_family_thm n i j hi hij hj hsq hpr

/-- Proved from `three_power_row_thm` (`I3Families.lean`); the statement is that of `Challenge.lean`. -/
theorem three_power_row (b j : ℕ) (hb : 0 < b) (hj : 4 ≤ j) (hj2 : j ≤ (3 ^ b + 1) / 2) :
    3 ∣ Nat.gcd ((3 ^ b + 1).choose 3) ((3 ^ b + 1).choose j) :=
  three_power_row_thm b j hb hj hj2

/-- Proved from `prime_power_row_thm` (`I3Families.lean`); the statement is that of `Challenge.lean`. -/
theorem prime_power_row (n j p c : ℕ) (hn : 10 ≤ n) (hp : p.Prime) (hc : 0 < c)
    (hpm : n - 1 = p ^ c) (hj : 4 ≤ j) (hj2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ Nat.gcd (n.choose 3) (n.choose j) :=
  prime_power_row_thm n j p c hn hp hc hpm hj hj2

/-- Proved from `odd_part_row_thm` (`I3Families.lean`); the statement is that of `Challenge.lean`. -/
theorem odd_part_row (n j k u : ℕ) (hu : u * 2 ^ k = n.choose 3) (hodd : Odd u)
    (hlt : (n / 2).choose 3 < u) (hj : 4 ≤ j) (hj2 : j ≤ n / 2) :
    ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) :=
  odd_part_row_thm n j k u hu hodd hlt hj hj2

/-- Proved from `off_sixteen_thm` (`I3Families.lean`); the statement is that of `Challenge.lean`. -/
theorem off_sixteen (n j : ℕ) (hn : 8 ≤ n) (h4 : 4 ∣ n) (h16 : ¬ 16 ∣ n)
    (hj : 4 ≤ j) (hj2 : j ≤ n / 2) :
    ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) :=
  off_sixteen_thm n j hn h4 h16 hj hj2

/-- Proved from `covered_more_thm` (`I3Families.lean`); the statement is that of `Challenge.lean`. -/
theorem covered_more (n j : ℕ) (hj : 3 < j) (hn : j ≤ n / 2)
    (hc : CoveredMore n j) : Common n 3 j :=
  covered_more_thm n j hj hn hc

/-! ## The version 0.4.0 theorems, from `GapLaws.lean` -/

/-- Proved from `odd_part_gap_law_thm` (`GapLaws.lean`); the statement is that of `Challenge.lean`. -/
theorem odd_part_gap_law (n j d u k : ℕ) (hj : 4 ≤ j) (hd : n = 2 * j + d)
    (hu : u * 2 ^ k = n) (hodd : Odd u)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    u ∣ 3 * d :=
  odd_part_gap_law_thm n j d u k hj hd hu hodd bad


/-- Proved from `even_gap_law_thm` (`GapLaws.lean`); the statement is that of `Challenge.lean`. -/
theorem even_gap_law (n j d : ℕ) (hn : 8 ≤ n) (hj : 4 ≤ j) (he : 2 ∣ n)
    (hd : n = 2 * j + d)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    2 ≤ d ∧ (n - 1) ∣ 3 * (d - 1) * (d + 1) :=
  even_gap_law_thm n j d hn hj he hd bad


/-- Proved from `half_gap_law_thm` (`GapLaws.lean`); the statement is that of `Challenge.lean`. -/
theorem half_gap_law (n j d u k : ℕ) (hj : 4 ≤ j) (hd : n = 2 * j + d)
    (hu : u * 2 ^ k = n - 2) (hodd : Odd u)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    u ∣ 3 * d * (d - 2) * (d + 2) :=
  half_gap_law_thm n j d u k hj hd hu hodd bad


/-- Proved from `half_prime_power_row_thm` (`GapLaws.lean`); the statement is that of `Challenge.lean`. -/
theorem half_prime_power_row (n j p e : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (he : 0 < e)
    (hn : n = 2 * p ^ e + 2) (h16 : 16 ≤ n) (hj : 4 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ Nat.gcd (n.choose 3) (n.choose j) :=
  half_prime_power_row_thm n j p e hp hp5 he hn h16 hj h2


/-- Proved from `three_prime_power_row_thm` (`GapLaws.lean`); the statement is that of `Challenge.lean`. -/
theorem three_prime_power_row (n j p e : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (he : 0 < e)
    (hn : n = 3 * p ^ e + 1) (h4 : 4 ∣ n) (h16 : 16 ≤ n) (hj : 4 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ Nat.gcd (n.choose 3) (n.choose j) :=
  three_prime_power_row_thm n j p e hp hp5 he hn h4 h16 hj h2


/-- Proved from `covered_r4_thm` (`GapLaws.lean`); the statement is that of `Challenge.lean`. -/
theorem covered_r4 (n j : ℕ) (hj : 3 < j) (hn : j ≤ n / 2) (hc : CoveredR4 n j) : Common n 3 j :=
  covered_r4_thm n j hj hn hc


/-! ## The version 0.5.0 theorems, from `RowFamilies.lean` -/

/-- Proved from `half_c_identity_thm` (`RowFamilies.lean`); the statement is that of `Challenge.lean`. -/
theorem half_c_identity (c x q t : ℤ) :
    4 * c ^ 2 * ((2 * (x * q + t - 1)) ^ 2 - 1) =
      (2 * c * x + 1) * (4 * q ^ 2 * (2 * c * x - 1) + 16 * c * q * (t - 1)) +
        4 * ((q - 2 * c * (t - 1)) ^ 2 - c ^ 2) :=
  half_c_identity_thm c x q t


/-- Proved from `odd_c_identity_plus_thm` (`RowFamilies.lean`); the statement is that of `Challenge.lean`. -/
theorem odd_c_identity_plus (c x t : ℤ) :
    c ^ 3 * ((t * x + 1) * ((t * x + 1) ^ 2 - 4)) =
      (c * x - 1) * (t ^ 3 * ((c * x) ^ 2 + c * x + 1) + 3 * t ^ 2 * c * (c * x + 1) - t * c ^ 2) +
        (t + 3 * c) * (t + c) * (t - c) :=
  odd_c_identity_plus_thm c x t


/-- Proved from `odd_c_identity_minus_thm` (`RowFamilies.lean`); the statement is that of `Challenge.lean`. -/
theorem odd_c_identity_minus (c x t : ℤ) :
    c ^ 3 * ((t * x - 1) * ((t * x - 1) ^ 2 - 4)) =
      (c * x - 1) * (t ^ 3 * ((c * x) ^ 2 + c * x + 1) - 3 * t ^ 2 * c * (c * x + 1) - t * c ^ 2) +
        (t - 3 * c) * (t - c) * (t + c) :=
  odd_c_identity_minus_thm c x t


/-- Proved from `half_odd_multiple_prime_power_row_thm` (`RowFamilies.lean`); the statement is that of `Challenge.lean`. -/
theorem half_odd_multiple_prime_power_row (n j c p e : ℕ) (hc1 : 1 ≤ c) (hc : Odd c)
    (hp : p.Prime) (hp5 : 5 ≤ p) (he : 0 < e) (hn : n = 2 * c * p ^ e + 2)
    (hx : 48 * c ^ 2 ≤ p ^ e) (h16 : 16 ≤ n) (hj : 4 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ Nat.gcd (n.choose 3) (n.choose j) :=
  half_odd_multiple_prime_power_row_thm n j c p e hc1 hc hp hp5 he hn hx h16 hj h2


/-- Proved from `odd_multiple_prime_power_row_thm` (`RowFamilies.lean`); the statement is that of `Challenge.lean`. -/
theorem odd_multiple_prime_power_row (n j c p e : ℕ) (hc1 : 1 ≤ c) (hc : Odd c)
    (hp : p.Prime) (hp5 : 5 ≤ p) (he : 0 < e) (hn : n = c * p ^ e + 1) (h4 : 4 ∣ n)
    (hx : 24 * c ^ 2 - 6 * c + 1 ≤ p ^ e) (h16 : 16 ≤ n) (hj : 4 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ Nat.gcd (n.choose 3) (n.choose j) :=
  odd_multiple_prime_power_row_thm n j c p e hc1 hc hp hp5 he hn h4 hx h16 hj h2


/-- Proved from `covered_r5_thm` (`RowFamilies.lean`); the statement is that of `Challenge.lean`. -/
theorem covered_r5 (n j : ℕ) (hj : 3 < j) (hn : j ≤ n / 2) (hc : CoveredR5 n j) : Common n 3 j :=
  covered_r5_thm n j hj hn hc


/-! ## The version 0.6.0 theorems, from `UniformGap.lean` -/

/-- Proved from `uniform_gap_law_thm` (`UniformGap.lean`); the statement is that of `Challenge.lean`. -/
theorem uniform_gap_law (n i j m : ℕ) (hij : i ≤ j) (hm : m ∣ n.descFactorial i)
    (hpr : ∀ q, q.Prime → q ∣ m → i < q)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    m ∣ j.descFactorial i :=
  uniform_gap_law_thm n i j m hij hm hpr bad


/-- Proved from `uniform_shift_gap_law_thm` (`UniformGap.lean`); the statement is that of `Challenge.lean`. -/
theorem uniform_shift_gap_law (n i j t m : ℕ) (hti : t < i) (hij : i ≤ j) (hm : m ∣ n - t)
    (hpr : ∀ q, q.Prime → q ∣ m → i < q)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    m ∣ j.descFactorial (t + 1) :=
  uniform_shift_gap_law_thm n i j t m hti hij hm hpr bad


/-- Proved from `covered_uniform_thm` (`UniformGap.lean`); the statement is that of `Challenge.lean`. -/
theorem covered_uniform (n i j : ℕ) (hij : i ≤ j) (hc : CoveredU n i j) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  covered_uniform_thm n i j hij hc


/-- Proved from `i4_gap_law_zero_thm` (`UniformGap.lean`); the statement is that of `Challenge.lean`. -/
theorem i4_gap_law_zero (n j u : ℕ) (hj : 4 ≤ j) (hu : u ∣ n) (hc : Nat.Coprime u 6)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ 4 ≤ p ∧ p ∣ Nat.gcd (n.choose 4) (n.choose j)) :
    u ∣ j :=
  i4_gap_law_zero_thm n j u hj hu hc bad


/-- Proved from `i4_gap_law_one_thm` (`UniformGap.lean`); the statement is that of `Challenge.lean`. -/
theorem i4_gap_law_one (n j u : ℕ) (hj : 4 ≤ j) (hu : u ∣ n - 1) (hc : Nat.Coprime u 6)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ 4 ≤ p ∧ p ∣ Nat.gcd (n.choose 4) (n.choose j)) :
    u ∣ j * (j - 1) :=
  i4_gap_law_one_thm n j u hj hu hc bad


/-- Proved from `i4_gap_law_two_thm` (`UniformGap.lean`); the statement is that of `Challenge.lean`. -/
theorem i4_gap_law_two (n j u : ℕ) (hj : 4 ≤ j) (hu : u ∣ n - 2) (hc : Nat.Coprime u 6)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ 4 ≤ p ∧ p ∣ Nat.gcd (n.choose 4) (n.choose j)) :
    u ∣ j * (j - 1) * (j - 2) :=
  i4_gap_law_two_thm n j u hj hu hc bad


/-- Proved from `i4_gap_law_three_thm` (`UniformGap.lean`); the statement is that of `Challenge.lean`. -/
theorem i4_gap_law_three (n j u : ℕ) (hj : 4 ≤ j) (hu : u ∣ n - 3) (hc : Nat.Coprime u 6)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ 4 ≤ p ∧ p ∣ Nat.gcd (n.choose 4) (n.choose j)) :
    u ∣ j * (j - 1) * (j - 2) * (j - 3) :=
  i4_gap_law_three_thm n j u hj hu hc bad


/-- Proved from `covered_i4_thm` (`UniformGap.lean`); the statement is that of `Challenge.lean`. -/
theorem covered_i4 (n j : ℕ) (hj : 4 ≤ j) (hc : CoveredI4 n j) :
    ∃ p : ℕ, p.Prime ∧ 4 ≤ p ∧ p ∣ Nat.gcd (n.choose 4) (n.choose j) :=
  covered_i4_thm n j hj hc


/-- Proved from `i4_half_prime_power_row_thm` (`UniformGap.lean`); the statement is that of `Challenge.lean`. -/
theorem i4_half_prime_power_row (n j p e t : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (he : 0 < e)
    (ht : t < 4) (hn : n = 2 * p ^ e + t) (hj : 5 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 4 ≤ q ∧ q ∣ Nat.gcd (n.choose 4) (n.choose j) :=
  i4_half_prime_power_row_thm n j p e t hp hp5 he ht hn hj h2


/-- Proved from `even_multiple_prime_power_row_thm` (`UniformGap.lean`); the statement is that of `Challenge.lean`. -/
theorem even_multiple_prime_power_row (n j C p e : ℕ) (hC : 4 ∣ C) (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : 0 < e) (hx : 4 * C ≤ p ^ e) (hn : n = C * p ^ e) (hj : 4 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ Nat.gcd (n.choose 3) (n.choose j) :=
  even_multiple_prime_power_row_thm n j C p e hC hp hp5 he hx hn hj h2


/-- Proved from `i4_three_prime_power_row_thm` (`UniformGap.lean`); the statement is that of `Challenge.lean`. -/
theorem i4_three_prime_power_row (n j p e t : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (he : 0 < e)
    (ht : t < 4) (hn : n = 3 * p ^ e + t) (hj : 5 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 4 ≤ q ∧ q ∣ Nat.gcd (n.choose 4) (n.choose j) :=
  i4_three_prime_power_row_thm n j p e t hp hp5 he ht hn hj h2


/-- Proved from `covered_r6_thm` (`UniformGap.lean`); the statement is that of `Challenge.lean`. -/
theorem covered_r6 (n j : ℕ) (hj : 3 < j) (hn : j ≤ n / 2) (hc : CoveredR6 n j) : Common n 3 j :=
  covered_r6_thm n j hj hn hc


/-- Proved from `covered_i4_r6_thm` (`UniformGap.lean`); the statement is that of `Challenge.lean`. -/
theorem covered_i4_r6 (n j : ℕ) (hj : 5 ≤ j) (h2 : j ≤ n / 2) (hc : CoveredI4R6 n j) :
    ∃ q : ℕ, q.Prime ∧ 4 ≤ q ∧ q ∣ Nat.gcd (n.choose 4) (n.choose j) :=
  covered_i4_r6_thm n j hj h2 hc


/-! ## The version 0.7.0 theorems, from `RoughRows.lean` -/

/-- Proved from `lucas_witness_self_thm` (`RoughRows.lean`); the statement is that of `Challenge.lean`. -/
theorem lucas_witness_self (n i j : ℕ) (hi : i.Prime) (hn : n % i ^ 2 < i) (hj : n % i < j % i) :
    ∃ q : ℕ, q.Prime ∧ i ≤ q ∧ q ∣ Nat.gcd (n.choose i) (n.choose j) :=
  lucas_witness_self_thm n i j hi hn hj


/-- Proved from `large_divisor_successor_row_thm` (`RoughRows.lean`); the statement is that of `Challenge.lean`. -/
theorem large_divisor_successor_row (n i j u v C : ℕ) (hi : 2 ≤ i) (hij : i < j) (h2 : j ≤ n / 2)
    (hn : n = C * u) (hpr : ∀ q, q.Prime → q ∣ u → i < q)
    (hv : v ∣ n - 1) (hprv : ∀ q, q.Prime → q ∣ v → i < q) (hs : C ^ 2 + 4 ≤ 4 * v) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  large_divisor_successor_row_thm n i j u v C hi hij h2 hn hpr hv hprv hs


/-- Proved from `large_odd_divisor_row_thm` (`RoughRows.lean`); the statement is that of `Challenge.lean`. -/
theorem large_odd_divisor_row (n j C u : ℕ) (hn : n = C * u) (hC : 4 ∣ C) (hodd : Odd u)
    (h3 : ¬ 3 ∣ u ∨ 3 ∣ C)
    (hs : 3 * (C - 2) * (C ^ 2 - 4) < (n - 1) * (n / 2 - 1))
    (hj : 4 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ Nat.gcd (n.choose 3) (n.choose j) :=
  large_odd_divisor_row_thm n j C u hn hC hodd h3 hs hj h2


/-- Proved from `large_odd_divisor_row_of_bound_thm` (`RoughRows.lean`); the statement is that of `Challenge.lean`. -/
theorem large_odd_divisor_row_of_bound (n j C u : ℕ) (hn : n = C * u) (hC : 4 ∣ C) (hodd : Odd u)
    (h3 : ¬ 3 ∣ u ∨ 3 ∣ C) (hb : 8 * C + 24 ≤ u ^ 2) (hj : 4 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ Nat.gcd (n.choose 3) (n.choose j) :=
  large_odd_divisor_row_of_bound_thm n j C u hn hC hodd h3 hb hj h2


/-- Proved from `i5_half_prime_power_row_thm` (`RoughRows.lean`); the statement is that of `Challenge.lean`. -/
theorem i5_half_prime_power_row (n j p e t : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (he : 0 < e)
    (ht : t < 2) (hn : n = 2 * p ^ e + t) (hj : 6 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q ∣ Nat.gcd (n.choose 5) (n.choose j) :=
  i5_half_prime_power_row_thm n j p e t hp hp7 he ht hn hj h2


/-- Proved from `i5_half_power_midpoint_thm` (`RoughRows.lean`); the statement is that of `Challenge.lean`. -/
theorem i5_half_power_midpoint (n p e t : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (he : 0 < e) (ht : t < 4)
    (hn : n = 2 * p ^ e + t) :
    ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q ∣ Nat.gcd (n.choose 5) (n.choose (p ^ e)) :=
  i5_half_power_midpoint_thm n p e t hp hp7 he ht hn


/-- Proved from `covered_r7_thm` (`RoughRows.lean`); the statement is that of `Challenge.lean`. -/
theorem covered_r7 (n j : ℕ) (hj : 3 < j) (hn : j ≤ n / 2) (hc : CoveredR7 n j) : Common n 3 j :=
  covered_r7_thm n j hj hn hc


/-- Proved from `covered_i4_r7_thm` (`RoughRows.lean`); the statement is that of `Challenge.lean`. -/
theorem covered_i4_r7 (n j : ℕ) (hj : 5 ≤ j) (h2 : j ≤ n / 2) (hc : CoveredI4R7 n j) :
    ∃ q : ℕ, q.Prime ∧ 4 ≤ q ∧ q ∣ Nat.gcd (n.choose 4) (n.choose j) :=
  covered_i4_r7_thm n j hj h2 hc


/-- Proved from `covered_i5_r7_thm` (`RoughRows.lean`); the statement is that of `Challenge.lean`. -/
theorem covered_i5_r7 (n j : ℕ) (hj : 6 ≤ j) (h2 : j ≤ n / 2) (hc : CoveredI5R7 n j) :
    ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q ∣ Nat.gcd (n.choose 5) (n.choose j) :=
  covered_i5_r7_thm n j hj h2 hc


end Farm699

end
