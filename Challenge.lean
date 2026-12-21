module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Challenge: Erdős Problem #699 — covered families at index $i = 3$ and exact upstream reductions

[Erdős Problem #699](https://www.erdosproblems.com/699) asks whether for all $1 \le i < j \le n / 2$ there is a
prime $p \ge i$ dividing both $\binom{n}{i}$ and $\binom{n}{j}$, equivalently dividing their greatest
common divisor. In Lean the statement is `Farm699.Original`, the proposition of
[`FormalConjectures/ErdosProblems/699.lean`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjectures/ErdosProblems/699.lean)
of google-deepmind/formal-conjectures (commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35`), copied word for word, and `Farm699.Large`
is its variant with the extra hypothesis $j^2 < n$. The conjecture is open and is **not** claimed here.

This file states eleven results of the repository; each is left as a `sorry` here and proved in
`Solution.lean`. The definitions they mention are copied word for word from the project files
(`Pinned.lean`, `Witnesses.lean` and `Bridge.lean`), so that this file depends on Mathlib only.
Below, $g(n, j)$ is $\gcd\bigl(\binom{n}{3}, \binom{n}{j}\bigr)$.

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

end Farm699

end
