module

public import Bridge

/-!
# Solution: Erdős Problem #699 — covered families at index $i = 3$ and exact upstream reductions

Proves the eleven theorems stated in `Challenge.lean`. Each proof applies a backing theorem of the
project to its arguments: `family_thm`, `familyThree_thm` and `familyAll_thm` (`Family699.lean`),
`center_thm`, `offFour_thm` and `centerAll_thm` (`Center699.lean`), `split_thm` (`Witnesses.lean`),
and `goal_bridge_thm`, `covered_case_thm`, `exact_reduction_thm` and `variant_reduction_thm`
(`Bridge.lean`), over the definitions `Original` and `Large` (`Pinned.lean`), `Goal` and `Region`
(`Witnesses.lean`), `Covered`, `Common`, `Remainder` and `HighRemainder` (`Bridge.lean`). The
statements are the same as in `Challenge.lean`, and the definitions they mention are those of the
files whose text `Challenge.lean` copies. There is no `sorry`, `admit` or `native_decide` in this
file or in anything it imports, and the eleven theorems depend only on `propext`,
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

end Farm699

end
