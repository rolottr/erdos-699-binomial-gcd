module

public import Pinned
public import Family699
public import Center699
public import Witnesses

@[expose] public section

namespace Farm699

def Covered (n j : ℕ) : Prop :=
  (30 ≤ n ∧ ¬ 4 ∣ n) ∨
  (1000002 ≤ n ∧ 10000*(n-2*j)^6 ≤ n^5) ∨
  (∃ t : ℕ, 7 ≤ t ∧ 8*n + 9*t = t^3 + 16 ∧ 24*j = t*(t-1)*(t+5)) ∨
  (∃ x : ℕ, 2 ≤ x ∧ 8*n + 9*(3*x+1) = (3*x+1)^3 + 16 ∧ 24*j = (3*x+1)*(3*x)*(3*x+6)) ∨
  (∃ x : ℕ, 8*(n-2) = (3*x+3)*(3*x)*(3*x+6) ∧ 24*j = (3*x+3)*(3*x+2)*(3*x+8))

def Common (n i j : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j)

def Remainder : Prop :=
  ∀ n i j : ℕ, 1 ≤ i → i < j → j ≤ n / 2 → n ≤ j^2 →
    ¬ (i = 3 ∧ Covered n j) → Common n i j

theorem goal_bridge_thm (n i j : ℕ) : Goal n i j ↔ Common n i j := by
  constructor
  · rintro ⟨p,h,a,b,c⟩
    exact ⟨p,h,a,Nat.dvd_gcd b c⟩
  · rintro ⟨p,h,a,b⟩
    exact ⟨p,h,a,dvd_trans b (Nat.gcd_dvd_left _ _),dvd_trans b (Nat.gcd_dvd_right _ _)⟩

theorem covered_case_thm (n j : ℕ) (hj : 3 < j) (hn : j ≤ n / 2)
    (hc : Covered n j) : Common n 3 j := by
  rcases hc with ⟨a,b⟩ | ⟨a,b⟩ | ⟨t,a,b,c⟩ | ⟨x,a,b,c⟩ | ⟨x,b,c⟩
  · exact offFour_thm n j a hj hn b
  · exact centerAll_thm n j a hj hn b
  · exact familyAll_thm n j t a hj hn b c
  · exact family_thm n j x a b c
  · exact ⟨3,by decide,le_rfl,familyThree_thm n j x (by omega) (by omega) b c⟩

theorem exact_reduction_thm : Original ↔ Large ∧ Remainder := by
  constructor
  · intro h
    exact ⟨fun n i j a b c _ => h n i j a b c, fun n i j a b c _ _ => h n i j a b c⟩
  · rintro ⟨high,rest⟩
    apply Farm699.split_thm
    · intro n i j a b c d
      apply (goal_bridge_thm n i j).mpr
      by_cases hc : i = 3 ∧ Covered n j
      · obtain ⟨rfl',hh⟩ := hc
        subst i
        exact covered_case_thm n j b c hh
      · exact rest n i j a b c d hc
    · intro n i j a b c d
      exact (goal_bridge_thm n i j).mpr (high n i j a b c d)

def HighRemainder : Prop :=
  ∀ n i j : ℕ, 1 ≤ i → i < j → j ≤ n / 2 → j^2 < n →
    ¬ (i = 3 ∧ Covered n j) → Common n i j

theorem variant_reduction_thm : Large ↔ HighRemainder := by
  constructor
  · intro h n i j a b c d _
    exact h n i j a b c d
  · intro h n i j a b c d
    by_cases hc : i = 3 ∧ Covered n j
    · obtain ⟨rfl,hj⟩ := hc
      exact covered_case_thm n j b c hj
    exact h n i j a b c d hc
end Farm699

end
