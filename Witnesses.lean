module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

/- Nonvacuity and split comparison. These statements do not prove the conjecture. -/
namespace Farm699
def Goal (n i j : ℕ) := ∃ p : ℕ, Nat.Prime p ∧ i ≤ p ∧
  p ∣ Nat.choose n i ∧ p ∣ Nat.choose n j
def Region (R : ℕ → ℕ → Prop) := ∀ n i j : ℕ,
  1 ≤ i → i < j → j ≤ n / 2 → R n j → Goal n i j
theorem split_thm (lo : Region (fun n j => n ≤ j^2)) (hi : Region (fun n j => j^2 < n)) :
    ∀ n i j : ℕ,
      1 ≤ i →
      i < j →
      j ≤ n / 2 →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  intro n i j a b c
  have g : Goal n i j := (le_or_gt n (j^2)).elim (lo n i j a b c) (hi n i j a b c)
  obtain ⟨p,h,d,e,f⟩ := g
  exact ⟨p,h,d,Nat.dvd_gcd e f⟩
example : ∃ n i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ n/2 ∧ n = j^2 :=
  ⟨9,2,3,by decide⟩
example : Goal 9 2 3 := ⟨2,by decide⟩
example : Nat.gcd (Nat.choose 10 3) (Nat.choose 10 5) = 12 := by decide
example : Goal 10 3 5 := ⟨3,by decide⟩
#print axioms split_thm
end Farm699

end
