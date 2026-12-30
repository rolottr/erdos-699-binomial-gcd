module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Squarefree

/-!
# Challenge: Erdős Problem #699 — covered families at index $i = 3$, uniform families for every index, and exact upstream reductions

[Erdős Problem #699](https://www.erdosproblems.com/699) asks whether for all $1 \le i < j \le n / 2$ there is a
prime $p \ge i$ dividing both $\binom{n}{i}$ and $\binom{n}{j}$, equivalently dividing their greatest
common divisor. In Lean the statement is `Farm699.Original`, the proposition of
[`FormalConjectures/ErdosProblems/699.lean`](https://github.com/google-deepmind/formal-conjectures/blob/052e41081fc7cd924311c33dbde51b56b2d6dd40/FormalConjectures/ErdosProblems/699.lean)
of google-deepmind/formal-conjectures (commit `052e41081fc7cd924311c33dbde51b56b2d6dd40`, the commit named in
`Pinned.lean`; the file is identical at `ecc6eb8fff91580c0a16ad135adae1d1323b2c35`), copied word for word, and `Farm699.Large`
is its variant with the extra hypothesis $j^2 < n$. The conjecture is open and is **not** claimed here.

This file states the eleven results of version 0.2.0, the thirteen results of version 0.3.0, the six
results of version 0.4.0, the six results of version 0.5.0, the thirteen results of version 0.6.0 and the nine results
of version 0.7.0;
each is left as a `sorry` here and proved in `Solution.lean`. The definitions they mention are copied word for word from the project files
(`Pinned.lean`, `Witnesses.lean`, `Bridge.lean`, `I3Families.lean`, `GapLaws.lean`, `RowFamilies.lean`,
`UniformGap.lean` and `RoughRows.lean`), so that this file depends on
Mathlib only. Below, $g(n, j)$ is $\gcd\bigl(\binom{n}{3}, \binom{n}{j}\bigr)$.

| Declaration | Meaning |
|---|---|
| `Farm699.family` | for $x \ge 2$, $8n + 9(3x + 1) = (3x + 1)^3 + 16$ and $24j = (3x + 1) \cdot 3x \cdot (3x + 6)$: a prime $p \ge 3$ divides $g(n, j)$ |
| `Farm699.familyThree` | for $n \ge 3$, $j \ge 3$, $8(n - 2) = (3x + 3) \cdot 3x \cdot (3x + 6)$ and $24j = (3x + 3)(3x + 2)(3x + 8)$: $3$ divides $g(n, j)$ |
| `Farm699.familyAll` | for $t \ge 7$, $3 < j \le n / 2$, $8n + 9t = t^3 + 16$ and $24j = t(t - 1)(t + 5)$: a prime $p \ge 3$ divides $g(n, j)$ |
| `Farm699.center` | for $n \ge 1000002$, $3 < j \le n / 2$, $4 \mid n$ and $10000 (n - 2j)^6 \le n^5$: a prime $p \ge 3$ divides $g(n, j)$ |
| `Farm699.offFour` | for $n \ge 30$, $3 < j \le n / 2$ and $4 \nmid n$: a prime $p \ge 3$ divides $g(n, j)$ |
| `Farm699.centerAll` | as `center`, without the condition $4 \mid n$ |
| `Farm699.split` | `Region` on $n \le j^2$ and on $j^2 < n$ together imply `Original` |
| `Farm699.goal_bridge` | `Goal n i j` (a prime $p \ge i$ dividing both coefficients) iff `Common n i j` (a prime $p \ge i$ dividing their gcd) |
| `Farm699.covered_case` | for $3 < j \le n / 2$ with `Covered n j`: `Common n 3 j` |
| `Farm699.exact_reduction` | `Original` iff `Large` and `Remainder` |
| `Farm699.variant_reduction` | `Large` iff `HighRemainder` |

`Remainder` and `HighRemainder` keep exactly the cases that `Covered n j` at index $i = 3$ does not
settle; the full conjecture `Original` and the large-$n$ variant `Large` are not proved here.
-/

@[expose] public section

namespace Farm699

section Upstream

/-- The conjecture `Erdos699.erdos_699` as a proposition, copied word for word from `Pinned.lean`. -/
def Original : Prop :=
    ∀ n i j : ℕ,
      1 ≤ i →
      i < j →
      j ≤ n / 2 →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j)

/-- The variant `Erdos699.erdos_699.variants.of_sq_lt` as a proposition, copied word for word from `Pinned.lean`. -/
def Large : Prop :=
    ∀ n i j : ℕ,
      1 ≤ i →
      i < j →
      j ≤ n / 2 →
      j ^ 2 < n →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j)

end Upstream

section Witnesses

/-- Copied word for word from `Witnesses.lean`. -/
def Goal (n i j : ℕ) := ∃ p : ℕ, Nat.Prime p ∧ i ≤ p ∧
  p ∣ Nat.choose n i ∧ p ∣ Nat.choose n j

/-- Copied word for word from `Witnesses.lean`. -/
def Region (R : ℕ → ℕ → Prop) := ∀ n i j : ℕ,
  1 ≤ i → i < j → j ≤ n / 2 → R n j → Goal n i j

end Witnesses

section Bridge

/-- Copied word for word from `Bridge.lean`. -/
def Covered (n j : ℕ) : Prop :=
  (30 ≤ n ∧ ¬ 4 ∣ n) ∨
  (1000002 ≤ n ∧ 10000*(n-2*j)^6 ≤ n^5) ∨
  (∃ t : ℕ, 7 ≤ t ∧ 8*n + 9*t = t^3 + 16 ∧ 24*j = t*(t-1)*(t+5)) ∨
  (∃ x : ℕ, 2 ≤ x ∧ 8*n + 9*(3*x+1) = (3*x+1)^3 + 16 ∧ 24*j = (3*x+1)*(3*x)*(3*x+6)) ∨
  (∃ x : ℕ, 8*(n-2) = (3*x+3)*(3*x)*(3*x+6) ∧ 24*j = (3*x+3)*(3*x+2)*(3*x+8))

/-- Copied word for word from `Bridge.lean`. -/
def Common (n i j : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j)

/-- Copied word for word from `Bridge.lean`. -/
def Remainder : Prop :=
  ∀ n i j : ℕ, 1 ≤ i → i < j → j ≤ n / 2 → n ≤ j^2 →
    ¬ (i = 3 ∧ Covered n j) → Common n i j

/-- Copied word for word from `Bridge.lean`. -/
def HighRemainder : Prop :=
  ∀ n i j : ℕ, 1 ≤ i → i < j → j ≤ n / 2 → j^2 < n →
    ¬ (i = 3 ∧ Covered n j) → Common n i j

end Bridge

end Farm699

/-! ## The statements, copied word for word from the project files -/

namespace Farm699

/-- The statement of `family_thm` (`Family699.lean`), copied word for word. -/
theorem family (n j x : ℕ) (hx : 2 ≤ x)
    (hn : 8*n + 9*(3*x+1) = (3*x+1)^3 + 16)
    (hj : 24*j = (3*x+1)*(3*x)*(3*x+6)) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  sorry

/-- The statement of `familyThree_thm` (`Family699.lean`), copied word for word. -/
theorem familyThree (n j x : ℕ) (hn0 : 3 ≤ n) (hj0 : 3 ≤ j)
    (hn : 8*(n-2) = (3*x+3)*(3*x)*(3*x+6))
    (hj : 24*j = (3*x+3)*(3*x+2)*(3*x+8)) :
    3 ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  sorry

/-- The statement of `familyAll_thm` (`Family699.lean`), copied word for word. -/
theorem familyAll (n j t : ℕ) (ht : 7 ≤ t) (hj0 : 3 < j) (hn0 : j ≤ n/2)
    (hn : 8*n + 9*t = t^3 + 16)
    (hj : 24*j = t*(t-1)*(t+5)) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  sorry

/-- The statement of `center_thm` (`Center699.lean`), copied word for word. -/
theorem center (n j : ℕ) (hn : 1000002 ≤ n) (hj : 3 < j) (h2 : j ≤ n/2)
    (h4 : 4 ∣ n) (gap : 10000*(n-2*j)^6 ≤ n^5) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  sorry

/-- The statement of `offFour_thm` (`Center699.lean`), copied word for word. -/
theorem offFour (n j : ℕ) (hn : 30 ≤ n) (hj : 3 < j) (h2 : j ≤ n/2)
    (h4 : ¬4 ∣ n) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  sorry

/-- The statement of `centerAll_thm` (`Center699.lean`), copied word for word. -/
theorem centerAll (n j : ℕ) (hn : 1000002 ≤ n) (hj : 3 < j) (h2 : j ≤ n/2)
    (gap : 10000*(n-2*j)^6 ≤ n^5) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  sorry

/-- The statement of `split_thm` (`Witnesses.lean`), copied word for word. -/
theorem split (lo : Region (fun n j => n ≤ j^2)) (hi : Region (fun n j => j^2 < n)) :
    ∀ n i j : ℕ,
      1 ≤ i →
      i < j →
      j ≤ n / 2 →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  sorry

/-- The statement of `goal_bridge_thm` (`Bridge.lean`), copied word for word. -/
theorem goal_bridge (n i j : ℕ) : Goal n i j ↔ Common n i j := by
  sorry

/-- The statement of `covered_case_thm` (`Bridge.lean`), copied word for word. -/
theorem covered_case (n j : ℕ) (hj : 3 < j) (hn : j ≤ n / 2)
    (hc : Covered n j) : Common n 3 j := by
  sorry

/-- The statement of `exact_reduction_thm` (`Bridge.lean`), copied word for word. -/
theorem exact_reduction : Original ↔ Large ∧ Remainder := by
  sorry

/-- The statement of `variant_reduction_thm` (`Bridge.lean`), copied word for word. -/
theorem variant_reduction : Large ↔ HighRemainder := by
  sorry

/-! ## Version 0.3.0: uniform families for every index, and new rows at index 3

The statements below are copied word for word from `Uniform.lean` and `I3Families.lean` (backing
theorems `*_thm`). The first two are divisibility lemmas; the next six are sufficient conditions on
`(n, i, j)` (and on a divisor `u` or `m`) for a prime `> i`, or a prime `≥ ℓ` in `large_divisor_family`,
to divide `gcd (n.choose i) (n.choose j)`; the last five are rows `n` at index `3` on which a prime
`≥ 3` (the prime `3` itself for `three_power_row`) divides `gcd (n.choose 3) (n.choose j)`. The full
conjecture `Original` remains open.

| Declaration | Meaning |
|---|---|
| `Farm699.shape_dvd` | for `i ≤ j`, `n.choose i` divides `n.choose j * j.choose i` |
| `Farm699.coprime_dvd_choose` | a divisor of `n.choose i` coprime to `gcd (n.choose i) (n.choose j)` divides `j.choose i` |
| `Farm699.large_divisor_family` | a divisor `u` of `n.choose i` with all primes `≥ ℓ` and `u > (n / 2).choose i`: a prime `≥ ℓ` divides the gcd |
| `Farm699.strict_large_divisor` | the same with all primes of `u` above `i`: a prime `> i` divides the gcd |
| `Farm699.prime_power_family` | if `n - k = p ^ c` with `p` prime, `i < p`, `k < i`, `c ≥ 1`: a prime `> i` divides the gcd |
| `Farm699.lucas_witness` | `p` prime, `n % p = k`, `k < i < p`, `k < j % p`: the prime `p` itself divides the gcd |
| `Farm699.radical_family` | `m` squarefree, `m ∣ n`, primes of `m` above `i`, `i < j < m`: a prime `> i` divides the gcd (proper divisors `m < n` included) |
| `Farm699.squarefree_family` | the instance `m = n` of `radical_family`: `n` squarefree without prime factor `≤ i`, a prime `> i` divides the gcd |
| `Farm699.three_power_row` | `n = 3 ^ b + 1` (`b ≥ 1`): `3` divides `gcd (n.choose 3) (n.choose j)` |
| `Farm699.prime_power_row` | `n - 1 = p ^ c` (`p` prime, `c ≥ 1`, `n ≥ 10`): a prime `≥ 3` divides the gcd |
| `Farm699.odd_part_row` | odd `u` with `u * 2 ^ k = n.choose 3` and `(n / 2).choose 3 < u`: a prime `≥ 3` divides the gcd |
| `Farm699.off_sixteen` | `n ≥ 8`, `4 ∣ n`, `16 ∤ n`: a prime `≥ 3` divides the gcd |
| `Farm699.covered_more` | for `3 < j ≤ n / 2` with `CoveredMore n j`: `Common n 3 j` |
-/

section I3Families

/-- Copied word for word from `I3Families.lean`. -/
def CoveredMore (n j : ℕ) : Prop :=
  Covered n j ∨ (8 ≤ n ∧ 4 ∣ n ∧ ¬ 16 ∣ n) ∨ (10 ≤ n ∧ IsPrimePow (n - 1))

end I3Families

/-! ## The version 0.3.0 statements, copied word for word from the project files -/

/-- The statement of `shape_dvd_thm` (`Uniform.lean`), copied word for word. -/
theorem shape_dvd (n i j : ℕ) (hij : i ≤ j) : n.choose i ∣ n.choose j * j.choose i := by
  sorry

/-- The statement of `coprime_dvd_choose_thm` (`Uniform.lean`), copied word for word. -/
theorem coprime_dvd_choose {n i j u : ℕ} (hij : i ≤ j) (hu : u ∣ n.choose i)
    (hc : Nat.Coprime u (Nat.gcd (n.choose i) (n.choose j))) : u ∣ j.choose i := by
  sorry

/-- The statement of `large_divisor_family_thm` (`Uniform.lean`), copied word for word. -/
theorem large_divisor_family (n i j u ℓ : ℕ) (hij : i ≤ j) (hu : u ∣ n.choose i)
    (hpr : ∀ q, Nat.Prime q → q ∣ u → ℓ ≤ q) (hlt : (n / 2).choose i < u) (hj : j ≤ n / 2) :
    ∃ p : ℕ, Nat.Prime p ∧ ℓ ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  sorry

/-- The statement of `strict_large_divisor_thm` (`Uniform.lean`), copied word for word. -/
theorem strict_large_divisor (n i j u : ℕ) (hij : i ≤ j) (hu : u ∣ n.choose i)
    (hpr : ∀ q, Nat.Prime q → q ∣ u → i < q) (hlt : (n / 2).choose i < u) (hj : j ≤ n / 2) :
    ∃ p : ℕ, Nat.Prime p ∧ i < p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  sorry

/-- The statement of `prime_power_family_thm` (`Uniform.lean`), copied word for word. -/
theorem prime_power_family (n i j k p c : ℕ) (hij : i < j) (hj : j ≤ n / 2)
    (hk : k < i) (hpn : n - k = p ^ c) (hp : p.Prime) (hip : i < p) (hc : 0 < c) :
    ∃ q : ℕ, q.Prime ∧ i < q ∧ q ∣ Nat.gcd (n.choose i) (n.choose j) := by
  sorry

/-- The statement of `lucas_witness_thm` (`Uniform.lean`), copied word for word. -/
theorem lucas_witness (n i j k p : ℕ) (hp : p.Prime) (hip : i < p) (hk : k < i)
    (hn : n % p = k) (hj : k < j % p) : p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  sorry

/-- The statement of `radical_family_thm` (`Uniform.lean`), copied word for word. -/
theorem radical_family (n i j m : ℕ) (hi : 1 ≤ i) (hij : i < j)
    (hm : Squarefree m) (hmn : m ∣ n) (hpr : ∀ q, Nat.Prime q → q ∣ m → i < q)
    (hjm : j < m) : ∃ p : ℕ, Nat.Prime p ∧ i < p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  sorry

/-- The statement of `squarefree_family_thm` (`Uniform.lean`), copied word for word. -/
theorem squarefree_family (n i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n / 2)
    (hsq : Squarefree n) (hpr : ∀ q, Nat.Prime q → q ∣ n → i < q) :
    ∃ p : ℕ, Nat.Prime p ∧ i < p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  sorry

/-- The statement of `three_power_row_thm` (`I3Families.lean`), copied word for word. -/
theorem three_power_row (b j : ℕ) (hb : 0 < b) (hj : 4 ≤ j) (hj2 : j ≤ (3 ^ b + 1) / 2) :
    3 ∣ Nat.gcd ((3 ^ b + 1).choose 3) ((3 ^ b + 1).choose j) := by
  sorry

/-- The statement of `prime_power_row_thm` (`I3Families.lean`), copied word for word. -/
theorem prime_power_row (n j p c : ℕ) (hn : 10 ≤ n) (hp : p.Prime) (hc : 0 < c)
    (hpm : n - 1 = p ^ c) (hj : 4 ≤ j) (hj2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  sorry

/-- The statement of `odd_part_row_thm` (`I3Families.lean`), copied word for word. -/
theorem odd_part_row (n j k u : ℕ) (hu : u * 2 ^ k = n.choose 3) (hodd : Odd u)
    (hlt : (n / 2).choose 3 < u) (hj : 4 ≤ j) (hj2 : j ≤ n / 2) :
    ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  sorry

/-- The statement of `off_sixteen_thm` (`I3Families.lean`), copied word for word. -/
theorem off_sixteen (n j : ℕ) (hn : 8 ≤ n) (h4 : 4 ∣ n) (h16 : ¬ 16 ∣ n)
    (hj : 4 ≤ j) (hj2 : j ≤ n / 2) :
    ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  sorry

/-- The statement of `covered_more_thm` (`I3Families.lean`), copied word for word. -/
theorem covered_more (n j : ℕ) (hj : 3 < j) (hn : j ≤ n / 2)
    (hc : CoveredMore n j) : Common n 3 j := by
  sorry


/-! ## Version 0.4.0: gap laws and two new row families

For a pair `(n, j)` with `n = 2 * j + d`, call `d` the *gap* of the pair.  The statements below are copied
word for word from `GapLaws.lean` (backing theorems `*_thm`).  The first three are laws satisfied by every
hypothetical counterexample at index $i = 3$ (a pair for which no prime $\ge 3$ divides
$\gcd\bigl(\binom{n}{3}, \binom{n}{j}\bigr)$): the odd part of `n` divides `3 * d`; on an even row
`n - 1` divides `3 * (d - 1) * (d + 1)`; the odd part of `n - 2` divides `3 * d * (d - 2) * (d + 2)`.
The next two are full rows on which every pair is settled, and `covered_r4` collects them with `CoveredMore`
and the pairs of even rows whose gap fails the `±1` congruence.  The full conjecture `Original` remains open.

| Declaration | Meaning |
|---|---|
| `Farm699.odd_part_gap_law` | `u * 2 ^ k = n` with `u` odd, `n = 2 * j + d`: `u ∣ 3 * d` |
| `Farm699.even_gap_law` | `n` even, `8 ≤ n`, `n = 2 * j + d`: `2 ≤ d` and `n - 1 ∣ 3 * (d - 1) * (d + 1)` |
| `Farm699.half_gap_law` | `u * 2 ^ k = n - 2` with `u` odd, `n = 2 * j + d`: `u ∣ 3 * d * (d - 2) * (d + 2)` |
| `Farm699.half_prime_power_row` | `n = 2 * p ^ e + 2` with `p ≥ 5` prime, `e ≥ 1`, `16 ≤ n`: a prime `≥ 3` divides the gcd for every `4 ≤ j ≤ n / 2` |
| `Farm699.three_prime_power_row` | `n = 3 * p ^ e + 1` with `p ≥ 5` prime, `e ≥ 1`, `4 ∣ n`, `16 ≤ n`: a prime `≥ 3` divides the gcd for every `4 ≤ j ≤ n / 2` |
| `Farm699.covered_r4` | for `3 < j ≤ n / 2` with `CoveredR4 n j`: `Common n 3 j` |
-/

section GapLaws

/-- Copied word for word from `GapLaws.lean`. -/
def HalfPrimePowerRow (n : ℕ) : Prop :=
  ∃ p e : ℕ, 5 ≤ p ∧ p.Prime ∧ 0 < e ∧ n = 2 * p ^ e + 2

/-- Copied word for word from `GapLaws.lean`. -/
def ThreePrimePowerRow (n : ℕ) : Prop :=
  ∃ p e : ℕ, 5 ≤ p ∧ p.Prime ∧ 0 < e ∧ n = 3 * p ^ e + 1 ∧ 4 ∣ n

/-- Copied word for word from `GapLaws.lean`. -/
def CoveredR4 (n j : ℕ) : Prop :=
  CoveredMore n j ∨ (16 ≤ n ∧ (HalfPrimePowerRow n ∨ ThreePrimePowerRow n)) ∨
  (8 ≤ n ∧ 2 ∣ n ∧ ¬ (n - 1) ∣ 3 * (n - 2 * j - 1) * (n - 2 * j + 1))

end GapLaws

/-! ## The version 0.4.0 statements, copied word for word from `GapLaws.lean` -/

/-- The statement of `odd_part_gap_law_thm` (`GapLaws.lean`), copied word for word. -/
theorem odd_part_gap_law (n j d u k : ℕ) (hj : 4 ≤ j) (hd : n = 2 * j + d)
    (hu : u * 2 ^ k = n) (hodd : Odd u)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    u ∣ 3 * d := by
  sorry

/-- The statement of `even_gap_law_thm` (`GapLaws.lean`), copied word for word. -/
theorem even_gap_law (n j d : ℕ) (hn : 8 ≤ n) (hj : 4 ≤ j) (he : 2 ∣ n)
    (hd : n = 2 * j + d)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    2 ≤ d ∧ (n - 1) ∣ 3 * (d - 1) * (d + 1) := by
  sorry

/-- The statement of `half_gap_law_thm` (`GapLaws.lean`), copied word for word. -/
theorem half_gap_law (n j d u k : ℕ) (hj : 4 ≤ j) (hd : n = 2 * j + d)
    (hu : u * 2 ^ k = n - 2) (hodd : Odd u)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    u ∣ 3 * d * (d - 2) * (d + 2) := by
  sorry

/-- The statement of `half_prime_power_row_thm` (`GapLaws.lean`), copied word for word. -/
theorem half_prime_power_row (n j p e : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (he : 0 < e)
    (hn : n = 2 * p ^ e + 2) (h16 : 16 ≤ n) (hj : 4 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  sorry

/-- The statement of `three_prime_power_row_thm` (`GapLaws.lean`), copied word for word. -/
theorem three_prime_power_row (n j p e : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (he : 0 < e)
    (hn : n = 3 * p ^ e + 1) (h4 : 4 ∣ n) (h16 : 16 ≤ n) (hj : 4 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  sorry

/-- The statement of `covered_r4_thm` (`GapLaws.lean`), copied word for word. -/
theorem covered_r4 (n j : ℕ) (hj : 3 < j) (hn : j ≤ n / 2) (hc : CoveredR4 n j) : Common n 3 j := by
  sorry


/-! ## Version 0.5.0: two further row families, and all three gap-law contrapositives

The statements below are copied word for word from `RowFamilies.lean` (backing theorems `*_thm`).  Write
$x = p^e$ for a prime power with $p \ge 5$.  The first three statements are the polynomial identities behind
the two row arguments.  The next two are full rows on which every pair is settled: they generalise the half
prime-power rows ($c = 1$) and the three prime-power rows ($c = 3$) of version 0.4.0 to every odd `c`, at the
price of a lower bound on $p^e$.  `covered_r5` collects `CoveredR4` with the contrapositives of the odd-part law
and of the half law.  The case $i = 3$ of the conjecture is **not** closed, and the full conjecture `Original`
remains open.

| Declaration | Meaning |
|---|---|
| `Farm699.half_c_identity` | `4c²(d² − 1) = (2cx + 1)·K + 4((q − 2c(t − 1))² − c²)` for `d = 2(xq + t − 1)` |
| `Farm699.odd_c_identity_plus` | `c³·d(d² − 4) = (cx − 1)·K + (t + 3c)(t + c)(t − c)` for `d = tx + 1` |
| `Farm699.odd_c_identity_minus` | `c³·d(d² − 4) = (cx − 1)·K + (t − 3c)(t − c)(t + c)` for `d = tx − 1` |
| `Farm699.half_odd_multiple_prime_power_row` | `n = 2c·p^e + 2`, `c` odd, `p^e ≥ 48c²`, `16 ≤ n`: a prime `≥ 3` divides the gcd for every `4 ≤ j ≤ n / 2` |
| `Farm699.odd_multiple_prime_power_row` | `n = c·p^e + 1`, `c` odd, `4 ∣ n`, `p^e ≥ 24c² − 6c + 1`, `16 ≤ n`: a prime `≥ 3` divides the gcd for every `4 ≤ j ≤ n / 2` |
| `Farm699.covered_r5` | for `3 < j ≤ n / 2` with `CoveredR5 n j`: `Common n 3 j` |
-/

section RowFamilies

/-- Copied word for word from `RowFamilies.lean`. -/
def CoveredR5 (n j : ℕ) : Prop :=
  CoveredR4 n j ∨
  (8 ≤ n ∧ 2 ∣ n ∧ ∃ u k : ℕ, u * 2 ^ k = n ∧ Odd u ∧ ¬ u ∣ 3 * (n - 2 * j)) ∨
  (8 ≤ n ∧ 2 ∣ n ∧ ∃ u k : ℕ, u * 2 ^ k = n - 2 ∧ Odd u ∧
    ¬ u ∣ 3 * (n - 2 * j) * (n - 2 * j - 2) * (n - 2 * j + 2))

end RowFamilies

/-! ## The version 0.5.0 statements, copied word for word from `RowFamilies.lean` -/

/-- The statement of `half_c_identity_thm` (`RowFamilies.lean`), copied word for word. -/
theorem half_c_identity (c x q t : ℤ) :
    4 * c ^ 2 * ((2 * (x * q + t - 1)) ^ 2 - 1) =
      (2 * c * x + 1) * (4 * q ^ 2 * (2 * c * x - 1) + 16 * c * q * (t - 1)) +
        4 * ((q - 2 * c * (t - 1)) ^ 2 - c ^ 2) := by
  sorry

/-- The statement of `odd_c_identity_plus_thm` (`RowFamilies.lean`), copied word for word. -/
theorem odd_c_identity_plus (c x t : ℤ) :
    c ^ 3 * ((t * x + 1) * ((t * x + 1) ^ 2 - 4)) =
      (c * x - 1) * (t ^ 3 * ((c * x) ^ 2 + c * x + 1) + 3 * t ^ 2 * c * (c * x + 1) - t * c ^ 2) +
        (t + 3 * c) * (t + c) * (t - c) := by
  sorry

/-- The statement of `odd_c_identity_minus_thm` (`RowFamilies.lean`), copied word for word. -/
theorem odd_c_identity_minus (c x t : ℤ) :
    c ^ 3 * ((t * x - 1) * ((t * x - 1) ^ 2 - 4)) =
      (c * x - 1) * (t ^ 3 * ((c * x) ^ 2 + c * x + 1) - 3 * t ^ 2 * c * (c * x + 1) - t * c ^ 2) +
        (t - 3 * c) * (t - c) * (t + c) := by
  sorry

/-- The statement of `half_odd_multiple_prime_power_row_thm` (`RowFamilies.lean`), copied word for word. -/
theorem half_odd_multiple_prime_power_row (n j c p e : ℕ) (hc1 : 1 ≤ c) (hc : Odd c)
    (hp : p.Prime) (hp5 : 5 ≤ p) (he : 0 < e) (hn : n = 2 * c * p ^ e + 2)
    (hx : 48 * c ^ 2 ≤ p ^ e) (h16 : 16 ≤ n) (hj : 4 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  sorry

/-- The statement of `odd_multiple_prime_power_row_thm` (`RowFamilies.lean`), copied word for word. -/
theorem odd_multiple_prime_power_row (n j c p e : ℕ) (hc1 : 1 ≤ c) (hc : Odd c)
    (hp : p.Prime) (hp5 : 5 ≤ p) (he : 0 < e) (hn : n = c * p ^ e + 1) (h4 : 4 ∣ n)
    (hx : 24 * c ^ 2 - 6 * c + 1 ≤ p ^ e) (h16 : 16 ≤ n) (hj : 4 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  sorry

/-- The statement of `covered_r5_thm` (`RowFamilies.lean`), copied word for word. -/
theorem covered_r5 (n j : ℕ) (hj : 3 < j) (hn : j ≤ n / 2) (hc : CoveredR5 n j) : Common n 3 j := by
  sorry


/-! ## Version 0.6.0: uniform gap laws for every index, index-4 gap laws, and full rows at index $i = 3$ and $i = 4$

The statements below are copied word for word from `UniformGap.lean` (backing theorems `*_thm`).  Write $x = p^e$.
The first two statements are gap laws at a general index: on a hypothetical counterexample $(n, i, j)$ a divisor of
the falling factorial $n (n-1) \cdots (n-i+1)$, or of one factor $n - t$ of it, whose prime factors all exceed $i$
divides the falling factorial of $j$ (of the same length, or of length $t + 1$). The three gap laws of version 0.4.0
are the instances of the shifted law at $i = 3$ without their factor $3$. `covered_uniform` is the contrapositive of
the shifted law for every index, and `covered_i4` the contrapositive of the four index-4 laws. The statements
`i4_half_prime_power_row` and `i4_three_prime_power_row` are full rows at index $4$: on $n = 2 p^e + t$ and on
$n = 3 p^e + t$, with $p \ge 5$ prime, $e \ge 1$ and $t < 4$, every pair $5 \le j \le n/2$ is settled (a prime
$\ge 4$ divides the gcd). `even_multiple_prime_power_row` is a full row at index $3$: on $n = C p^e$ with
$4 \mid C$ and $4C \le p^e$ every pair $4 \le j \le n/2$ is settled (a prime $\ge 3$ divides the gcd). The last
two statements collect these rows with the pair-level criteria: `covered_i4_r6` with `CoveredI4` at index $4$, and
`covered_r6` with `CoveredR5` at index $3$. The case $i = 3$ of the conjecture is **not** closed, and the full
conjecture `Original` remains open.

| Declaration | Meaning |
|---|---|
| `Farm699.uniform_gap_law` | `m ∣ n.descFactorial i`, primes of `m` above `i`, no prime `≥ i` in the gcd: `m ∣ j.descFactorial i` |
| `Farm699.uniform_shift_gap_law` | `t < i`, `m ∣ n - t`, primes of `m` above `i`, no prime `≥ i` in the gcd: `m ∣ j.descFactorial (t + 1)` |
| `Farm699.covered_uniform` | for `i ≤ j` with `CoveredU n i j`: a prime `≥ i` divides `gcd (n.choose i) (n.choose j)` |
| `Farm699.i4_gap_law_zero` | `u ∣ n`, `Coprime u 6`, no prime `≥ 4` in the gcd at index 4: `u ∣ j` |
| `Farm699.i4_gap_law_one` | `u ∣ n - 1`: `u ∣ j * (j - 1)` |
| `Farm699.i4_gap_law_two` | `u ∣ n - 2`: `u ∣ j * (j - 1) * (j - 2)` |
| `Farm699.i4_gap_law_three` | `u ∣ n - 3`: `u ∣ j * (j - 1) * (j - 2) * (j - 3)` |
| `Farm699.covered_i4` | for `4 ≤ j` with `CoveredI4 n j`: a prime `≥ 4` divides `gcd (n.choose 4) (n.choose j)` |
| `Farm699.i4_half_prime_power_row` | `n = 2 * p ^ e + t` with `p` a prime `≥ 5`, `e ≥ 1`, `t < 4`: a prime `≥ 4` divides the gcd at index 4 for every `5 ≤ j ≤ n / 2` |
| `Farm699.even_multiple_prime_power_row` | `n = C * p ^ e` with `4 ∣ C`, `p` a prime `≥ 5`, `e ≥ 1`, `4 * C ≤ p ^ e`: a prime `≥ 3` divides the gcd at index 3 for every `4 ≤ j ≤ n / 2` |
| `Farm699.i4_three_prime_power_row` | `n = 3 * p ^ e + t` with `p` a prime `≥ 5`, `e ≥ 1`, `t < 4`: a prime `≥ 4` divides the gcd at index 4 for every `5 ≤ j ≤ n / 2` |
| `Farm699.covered_r6` | for `3 < j ≤ n / 2` with `CoveredR6 n j`: a prime `≥ 3` divides `gcd (n.choose 3) (n.choose j)` |
| `Farm699.covered_i4_r6` | for `5 ≤ j ≤ n / 2` with `CoveredI4R6 n j`: a prime `≥ 4` divides `gcd (n.choose 4) (n.choose j)` |
-/

section UniformGap

/-- Copied word for word from `UniformGap.lean`. -/
def CoveredU (n i j : ℕ) : Prop :=
  ∃ t m, t < i ∧ m ∣ n - t ∧ (∀ q, q.Prime → q ∣ m → i < q) ∧ ¬ m ∣ j.descFactorial (t + 1)

/-- Copied word for word from `UniformGap.lean`. -/
def CoveredI4 (n j : ℕ) : Prop :=
  (∃ u, u ∣ n ∧ Nat.Coprime u 6 ∧ ¬ u ∣ j) ∨
    (∃ u, u ∣ n - 1 ∧ Nat.Coprime u 6 ∧ ¬ u ∣ j * (j - 1)) ∨
    (∃ u, u ∣ n - 2 ∧ Nat.Coprime u 6 ∧ ¬ u ∣ j * (j - 1) * (j - 2)) ∨
    ∃ u, u ∣ n - 3 ∧ Nat.Coprime u 6 ∧ ¬ u ∣ j * (j - 1) * (j - 2) * (j - 3)

/-- Copied word for word from `UniformGap.lean`. -/
def EvenMultiplePrimePowerRow (n : ℕ) : Prop :=
  ∃ C p e, 4 ∣ C ∧ 5 ≤ p ∧ p.Prime ∧ 0 < e ∧ 4 * C ≤ p ^ e ∧ n = C * p ^ e

/-- Copied word for word from `UniformGap.lean`. -/
def CoveredR6 (n j : ℕ) : Prop := CoveredR5 n j ∨ EvenMultiplePrimePowerRow n

/-- Copied word for word from `UniformGap.lean`. -/
def HalfPrimePowerRowI4 (n : ℕ) : Prop :=
  ∃ p e t, 5 ≤ p ∧ p.Prime ∧ 0 < e ∧ t < 4 ∧ n = 2 * p ^ e + t

/-- Copied word for word from `UniformGap.lean`. -/
def ThreePrimePowerRowI4 (n : ℕ) : Prop :=
  ∃ p e t, 5 ≤ p ∧ p.Prime ∧ 0 < e ∧ t < 4 ∧ n = 3 * p ^ e + t

/-- Copied word for word from `UniformGap.lean`. -/
def CoveredI4R6 (n j : ℕ) : Prop :=
  CoveredI4 n j ∨ HalfPrimePowerRowI4 n ∨ ThreePrimePowerRowI4 n

end UniformGap

/-! ## The version 0.6.0 statements, copied word for word from `UniformGap.lean` -/

/-- The statement of `uniform_gap_law_thm` (`UniformGap.lean`), copied word for word. -/
theorem uniform_gap_law (n i j m : ℕ) (hij : i ≤ j) (hm : m ∣ n.descFactorial i)
    (hpr : ∀ q, q.Prime → q ∣ m → i < q)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    m ∣ j.descFactorial i := by
  sorry

/-- The statement of `uniform_shift_gap_law_thm` (`UniformGap.lean`), copied word for word. -/
theorem uniform_shift_gap_law (n i j t m : ℕ) (hti : t < i) (hij : i ≤ j) (hm : m ∣ n - t)
    (hpr : ∀ q, q.Prime → q ∣ m → i < q)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    m ∣ j.descFactorial (t + 1) := by
  sorry

/-- The statement of `covered_uniform_thm` (`UniformGap.lean`), copied word for word. -/
theorem covered_uniform (n i j : ℕ) (hij : i ≤ j) (hc : CoveredU n i j) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  sorry

/-- The statement of `i4_gap_law_zero_thm` (`UniformGap.lean`), copied word for word. -/
theorem i4_gap_law_zero (n j u : ℕ) (hj : 4 ≤ j) (hu : u ∣ n) (hc : Nat.Coprime u 6)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ 4 ≤ p ∧ p ∣ Nat.gcd (n.choose 4) (n.choose j)) :
    u ∣ j := by
  sorry

/-- The statement of `i4_gap_law_one_thm` (`UniformGap.lean`), copied word for word. -/
theorem i4_gap_law_one (n j u : ℕ) (hj : 4 ≤ j) (hu : u ∣ n - 1) (hc : Nat.Coprime u 6)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ 4 ≤ p ∧ p ∣ Nat.gcd (n.choose 4) (n.choose j)) :
    u ∣ j * (j - 1) := by
  sorry

/-- The statement of `i4_gap_law_two_thm` (`UniformGap.lean`), copied word for word. -/
theorem i4_gap_law_two (n j u : ℕ) (hj : 4 ≤ j) (hu : u ∣ n - 2) (hc : Nat.Coprime u 6)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ 4 ≤ p ∧ p ∣ Nat.gcd (n.choose 4) (n.choose j)) :
    u ∣ j * (j - 1) * (j - 2) := by
  sorry

/-- The statement of `i4_gap_law_three_thm` (`UniformGap.lean`), copied word for word. -/
theorem i4_gap_law_three (n j u : ℕ) (hj : 4 ≤ j) (hu : u ∣ n - 3) (hc : Nat.Coprime u 6)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ 4 ≤ p ∧ p ∣ Nat.gcd (n.choose 4) (n.choose j)) :
    u ∣ j * (j - 1) * (j - 2) * (j - 3) := by
  sorry

/-- The statement of `covered_i4_thm` (`UniformGap.lean`), copied word for word. -/
theorem covered_i4 (n j : ℕ) (hj : 4 ≤ j) (hc : CoveredI4 n j) :
    ∃ p : ℕ, p.Prime ∧ 4 ≤ p ∧ p ∣ Nat.gcd (n.choose 4) (n.choose j) := by
  sorry

/-- The statement of `i4_half_prime_power_row_thm` (`UniformGap.lean`), copied word for word. -/
theorem i4_half_prime_power_row (n j p e t : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (he : 0 < e)
    (ht : t < 4) (hn : n = 2 * p ^ e + t) (hj : 5 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 4 ≤ q ∧ q ∣ Nat.gcd (n.choose 4) (n.choose j) := by
  sorry

/-- The statement of `even_multiple_prime_power_row_thm` (`UniformGap.lean`), copied word for word. -/
theorem even_multiple_prime_power_row (n j C p e : ℕ) (hC : 4 ∣ C) (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : 0 < e) (hx : 4 * C ≤ p ^ e) (hn : n = C * p ^ e) (hj : 4 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  sorry

/-- The statement of `i4_three_prime_power_row_thm` (`UniformGap.lean`), copied word for word. -/
theorem i4_three_prime_power_row (n j p e t : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (he : 0 < e)
    (ht : t < 4) (hn : n = 3 * p ^ e + t) (hj : 5 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 4 ≤ q ∧ q ∣ Nat.gcd (n.choose 4) (n.choose j) := by
  sorry

/-- The statement of `covered_r6_thm` (`UniformGap.lean`), copied word for word. -/
theorem covered_r6 (n j : ℕ) (hj : 3 < j) (hn : j ≤ n / 2) (hc : CoveredR6 n j) : Common n 3 j := by
  sorry

/-- The statement of `covered_i4_r6_thm` (`UniformGap.lean`), copied word for word. -/
theorem covered_i4_r6 (n j : ℕ) (hj : 5 ≤ j) (h2 : j ≤ n / 2) (hc : CoveredI4R6 n j) :
    ∃ q : ℕ, q.Prime ∧ 4 ≤ q ∧ q ∣ Nat.gcd (n.choose 4) (n.choose j) := by
  sorry


/-! ## Version 0.7.0: a Lucas witness at the index itself, large-divisor successor rows, large odd-divisor rows, and
half prime-power rows at index 5

The statements below are copied word for word from `RoughRows.lean` (backing theorems `*_thm`).  Write $x = p^e$ and
$g(n, i, j)$ for `gcd (n.choose i) (n.choose j)`. `lucas_witness_self` is a pair-level criterion for a prime index: if
$n \bmod i^2 < i$ and $n \bmod i < j \bmod i$, then the prime $i$ itself divides $g(n, i, j)$.
`large_divisor_successor_row` is a full-row family for every index $i \ge 2$: if $n = C u$, the primes of $u$ and of a
divisor $v$ of $n - 1$ all exceed $i$, and $C^2 + 4 \le 4v$, then a prime $\ge i$ divides $g(n, i, j)$ for every
$2 \le i < j \le n/2$. `large_odd_divisor_row` and `large_odd_divisor_row_of_bound` are full rows at index 3: on
$n = C u$ with $4 \mid C$, $u$ odd, $3 \nmid u$ or $3 \mid C$, and the inequality $3 (C-2)(C^2-4) < (n-1)(n/2-1)$
(resp. the bound $8C + 24 \le u^2$), a prime $\ge 3$ divides $g(n, 3, j)$ for every $4 \le j \le n/2$.
`i5_half_prime_power_row` is a full row at index 5 ($n = 2 p^e + t$, $p \ge 7$ prime, $e \ge 1$, $t < 2$: a prime
$\ge 5$ divides $g(n, 5, j)$ for every $6 \le j \le n/2$) and `i5_half_power_midpoint` settles the pair
$j = p^e$ on $n = 2 p^e + t$ with $t < 4$. The last three statements collect these rows with the earlier pair-level
criteria: `covered_r7` with `CoveredR6` at index 3, `covered_i4_r7` with `CoveredI4R6` at index 4, and
`covered_i5_r7` with `CoveredU` at index 5. The case $i = 3$ of the conjecture is **not** closed, and the full
conjecture `Original` remains open.

| Declaration | Meaning |
|---|---|
| `Farm699.lucas_witness_self` | `i` prime, `n % i ^ 2 < i`, `n % i < j % i`: a prime `≥ i` divides `gcd (n.choose i) (n.choose j)` |
| `Farm699.large_divisor_successor_row` | `n = C * u`, primes of `u` and of `v ∣ n - 1` above `i`, `C ^ 2 + 4 ≤ 4 * v`, `2 ≤ i < j ≤ n / 2`: a prime `≥ i` divides `gcd (n.choose i) (n.choose j)` |
| `Farm699.large_odd_divisor_row` | `n = C * u`, `4 ∣ C`, `u` odd, `3 ∤ u` or `3 ∣ C`, `3 * (C - 2) * (C ^ 2 - 4) < (n - 1) * (n / 2 - 1)`: a prime `≥ 3` divides the gcd at index 3 for every `4 ≤ j ≤ n / 2` |
| `Farm699.large_odd_divisor_row_of_bound` | the same with the bound `8 * C + 24 ≤ u ^ 2` |
| `Farm699.i5_half_prime_power_row` | `n = 2 * p ^ e + t` with `p` a prime `≥ 7`, `e ≥ 1`, `t < 2`: a prime `≥ 5` divides the gcd at index 5 for every `6 ≤ j ≤ n / 2` |
| `Farm699.i5_half_power_midpoint` | `n = 2 * p ^ e + t` with `p` a prime `≥ 7`, `e ≥ 1`, `t < 4`: a prime `≥ 5` divides `gcd (n.choose 5) (n.choose (p ^ e))` |
| `Farm699.covered_r7` | for `3 < j ≤ n / 2` with `CoveredR7 n j`: a prime `≥ 3` divides `gcd (n.choose 3) (n.choose j)` |
| `Farm699.covered_i4_r7` | for `5 ≤ j ≤ n / 2` with `CoveredI4R7 n j`: a prime `≥ 4` divides `gcd (n.choose 4) (n.choose j)` |
| `Farm699.covered_i5_r7` | for `6 ≤ j ≤ n / 2` with `CoveredI5R7 n j`: a prime `≥ 5` divides `gcd (n.choose 5) (n.choose j)` |
-/

section RoughRows

/-- Copied word for word from `RoughRows.lean`. -/
def LargeDivisorSuccessorRow (i n : ℕ) : Prop :=
  ∃ u v C, n = C * u ∧ (∀ q, q.Prime → q ∣ u → i < q) ∧ v ∣ n - 1 ∧ (∀ q, q.Prime → q ∣ v → i < q) ∧
    C ^ 2 + 4 ≤ 4 * v

/-- Copied word for word from `RoughRows.lean`. -/
def LargeOddDivisorRow (n : ℕ) : Prop :=
  ∃ C u, n = C * u ∧ 4 ∣ C ∧ Odd u ∧ (¬ 3 ∣ u ∨ 3 ∣ C) ∧ 8 * C + 24 ≤ u ^ 2

/-- Copied word for word from `RoughRows.lean`. -/
def HalfPrimePowerRowI5 (n : ℕ) : Prop :=
  ∃ p e t, 7 ≤ p ∧ p.Prime ∧ 0 < e ∧ t < 2 ∧ n = 2 * p ^ e + t

/-- Copied word for word from `RoughRows.lean`. -/
def CoveredR7 (n j : ℕ) : Prop := CoveredR6 n j ∨ LargeOddDivisorRow n ∨ LargeDivisorSuccessorRow 3 n

/-- Copied word for word from `RoughRows.lean`. -/
def CoveredI4R7 (n j : ℕ) : Prop := CoveredI4R6 n j ∨ LargeDivisorSuccessorRow 4 n

/-- Copied word for word from `RoughRows.lean`. -/
def CoveredI5R7 (n j : ℕ) : Prop := CoveredU n 5 j ∨ LargeDivisorSuccessorRow 5 n ∨ HalfPrimePowerRowI5 n

end RoughRows

/-! ## The version 0.7.0 statements, copied word for word from `RoughRows.lean` -/

/-- The statement of `lucas_witness_self_thm` (`RoughRows.lean`), copied word for word. -/
theorem lucas_witness_self (n i j : ℕ) (hi : i.Prime) (hn : n % i ^ 2 < i) (hj : n % i < j % i) :
    ∃ q : ℕ, q.Prime ∧ i ≤ q ∧ q ∣ Nat.gcd (n.choose i) (n.choose j) := by
  sorry

/-- The statement of `large_divisor_successor_row_thm` (`RoughRows.lean`), copied word for word. -/
theorem large_divisor_successor_row (n i j u v C : ℕ) (hi : 2 ≤ i) (hij : i < j) (h2 : j ≤ n / 2)
    (hn : n = C * u) (hpr : ∀ q, q.Prime → q ∣ u → i < q)
    (hv : v ∣ n - 1) (hprv : ∀ q, q.Prime → q ∣ v → i < q) (hs : C ^ 2 + 4 ≤ 4 * v) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  sorry

/-- The statement of `large_odd_divisor_row_thm` (`RoughRows.lean`), copied word for word. -/
theorem large_odd_divisor_row (n j C u : ℕ) (hn : n = C * u) (hC : 4 ∣ C) (hodd : Odd u)
    (h3 : ¬ 3 ∣ u ∨ 3 ∣ C)
    (hs : 3 * (C - 2) * (C ^ 2 - 4) < (n - 1) * (n / 2 - 1))
    (hj : 4 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  sorry

/-- The statement of `large_odd_divisor_row_of_bound_thm` (`RoughRows.lean`), copied word for word. -/
theorem large_odd_divisor_row_of_bound (n j C u : ℕ) (hn : n = C * u) (hC : 4 ∣ C) (hodd : Odd u)
    (h3 : ¬ 3 ∣ u ∨ 3 ∣ C) (hb : 8 * C + 24 ≤ u ^ 2) (hj : 4 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  sorry

/-- The statement of `i5_half_prime_power_row_thm` (`RoughRows.lean`), copied word for word. -/
theorem i5_half_prime_power_row (n j p e t : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (he : 0 < e)
    (ht : t < 2) (hn : n = 2 * p ^ e + t) (hj : 6 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q ∣ Nat.gcd (n.choose 5) (n.choose j) := by
  sorry

/-- The statement of `i5_half_power_midpoint_thm` (`RoughRows.lean`), copied word for word. -/
theorem i5_half_power_midpoint (n p e t : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (he : 0 < e) (ht : t < 4)
    (hn : n = 2 * p ^ e + t) :
    ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q ∣ Nat.gcd (n.choose 5) (n.choose (p ^ e)) := by
  sorry

/-- The statement of `covered_r7_thm` (`RoughRows.lean`), copied word for word. -/
theorem covered_r7 (n j : ℕ) (hj : 3 < j) (hn : j ≤ n / 2) (hc : CoveredR7 n j) : Common n 3 j := by
  sorry

/-- The statement of `covered_i4_r7_thm` (`RoughRows.lean`), copied word for word. -/
theorem covered_i4_r7 (n j : ℕ) (hj : 5 ≤ j) (h2 : j ≤ n / 2) (hc : CoveredI4R7 n j) :
    ∃ q : ℕ, q.Prime ∧ 4 ≤ q ∧ q ∣ Nat.gcd (n.choose 4) (n.choose j) := by
  sorry

/-- The statement of `covered_i5_r7_thm` (`RoughRows.lean`), copied word for word. -/
theorem covered_i5_r7 (n j : ℕ) (hj : 6 ≤ j) (h2 : j ≤ n / 2) (hc : CoveredI5R7 n j) :
    ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q ∣ Nat.gcd (n.choose 5) (n.choose j) := by
  sorry

end Farm699

end
