module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Farm699

theorem powers (h : ℕ) : 2^h % 9 = (2:ℕ)^(h%6)%9 := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    by_cases sm : h < 6
    · rw [Nat.mod_eq_of_lt sm]
    have e : h = h-6+6 := by omega
    calc
      2^h % 9 = 2^(h-6+6) % 9 := by rw [← e]
      _ = 2^(h-6) % 9 := by rw [pow_add, Nat.mul_mod]; norm_num
      _ = _ := by rw [ih (h-6) (by omega), show (h-6)%6 = h%6 by omega]

theorem noPower {n t : ℕ} (hm : n % 9 = 1)
    (lo : t^3 < 8*n) (hi : 8*n < (t+1)^3) (h : ℕ) : n ≠ 2^h := by
  intro he
  rw [he, powers] at hm
  have r : h%6 = 0 := by
    generalize hh : h%6 = s at hm ⊢
    have hs : s < 6 := by omega
    interval_cases s <;> norm_num at *
  have e : 8*n = (2*2^(2*(h/6)))^3 := by
    rw [he, mul_pow, ← pow_mul, show 2*(h/6)*3 = h by omega]
    rfl
  rw [e] at lo hi
  by_cases a : (2*2^(2*(h/6))) ≤ t
  · exact (not_lt_of_ge (Nat.pow_le_pow_left a 3)) lo
  · exact (not_lt_of_ge (Nat.pow_le_pow_left (by omega : t+1 ≤ 2*2^(2*(h/6))) 3)) hi

theorem transfer {p n j : ℕ} (hp : p.Prime) (hn : p ∣ n)
    (hj : ¬ p ∣ j) : p ∣ n.choose j := by
  cases n with
  | zero => cases j with
    | zero => exact False.elim (hj (dvd_zero _))
    | succ k => simp
  | succ m =>
    cases j with
    | zero => exact False.elim (hj (dvd_zero _))
    | succ k =>
      have d := dvd_mul_of_dvd_left hn (m.choose k)
      rw [Nat.add_one_mul_choose_eq] at d
      exact (hp.dvd_mul.mp d).resolve_right hj

/-- At t = 3x+1, the row is congruent to 1 mod 9 and cannot be a power of two. -/
theorem family_thm (n j x : ℕ) (hx : 2 ≤ x)
    (hn : 8*n + 9*(3*x+1) = (3*x+1)^3 + 16)
    (hj : 24*j = (3*x+1)*(3*x)*(3*x+6)) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  have hm : n%9 = 1 := by ring_nf at hn; omega
  have lo : (3*x)^3 < 8*n := by nlinarith
  have hi : 8*n < (3*x+1)^3 := by nlinarith
  obtain ⟨h,m,odd,e⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
  have ne : m ≠ 1 := by
    intro he
    rw [he,mul_one] at e
    exact noPower hm lo hi h e
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd ne
  have dn : p ∣ n := e.symm ▸ dvd_mul_of_dvd_right hd (2^h)
  have p2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨a,ha⟩ := odd
    omega
  have p3 : ¬ p ∣ 3 := by
    intro d
    have hh := ((Nat.dvd_prime Nat.prime_three).mp d).resolve_left hp.ne_one
    rw [hh] at dn
    omega
  have pj : ¬ p ∣ j := by
    intro pd
    let t := 3*x+1
    have hg : 8 ≤ t^2 + 3*t := by dsimp [t]; nlinarith
    let B := t^2+3*t-8
    have hb : B+8 = t^2+3*t := by dsimp [B]; omega
    have id : (t^2+7*t+8)*n = 3*B*j+16 := by
      have mul : 8*((t^2+7*t+8)*n) = 8*(3*B*j+16) := by
        calc
          _ = (t^2+7*t+8)*(8*n) := by ring
          _ = B*(24*j)+128 := by
            rw [hj]
            dsimp [t] at *
            nlinarith only [congrArg (fun z => ((3*x+1)^2+7*(3*x+1)+8)*z) hn,
              congrArg (fun z => (3*x+1)*(3*x)*(3*x+6)*z) hb]
          _ = _ := by ring
      omega
    have d1 := dvd_mul_of_dvd_right dn (t^2+7*t+8)
    rw [id] at d1
    have d2 := dvd_mul_of_dvd_right pd (3*B)
    have d3 : p ∣ 2^4 := (Nat.dvd_add_right d2).mp d1
    exact p2 (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow d3)).resolve_left hp.ne_one)
  exact ⟨p,hp,by have := hp.two_le; omega,Nat.dvd_gcd (transfer hp dn p3) (transfer hp dn pj)⟩

theorem three (n : ℕ) :
    6 * n.choose 3 = n*(n-1)*(n-2) := by
  rw [show (6:ℕ) = Nat.factorial 3 by decide, ← Nat.descFactorial_eq_factorial_mul_choose]
  simp [Nat.descFactorial]
  ring

/-- At t = 3x+3, the common prime 3 itself works. -/
theorem familyThree_thm (n j x : ℕ) (hn0 : 3 ≤ n) (hj0 : 3 ≤ j)
    (hn : 8*(n-2) = (3*x+3)*(3*x)*(3*x+6))
    (hj : 24*j = (3*x+3)*(3*x+2)*(3*x+8)) :
    3 ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  have hj1 : 24*(j-1) = (3*x+6)*(9*x^2+21*x+4) := by
    have : 24*(j-1)+24 = 24*j := by omega
    nlinarith
  have hj2 : 24*(j-2) = (3*x)*(9*x^2+39*x+46) := by
    have : 24*(j-2)+48 = 24*j := by omega
    nlinarith
  let F := (3*x+2)*(3*x+8)*(9*x^2+21*x+4)*(9*x^2+39*x+46)
  have f : ¬3 ∣ F := by
    dsimp [F]
    ring_nf
    omega
  have rel : 1728*(j*(j-1)*(j-2)) = (n-2)*F := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8)
    calc
      _ = (24*j)*(24*(j-1))*(24*(j-2)) := by ring
      _ = 8*(n-2)*F := by rw [hj,hj1,hj2,hn]; dsimp [F]; ring
      _ = _ := by ring
  have id : 1728*n*(n-1)*j.choose 3 = n.choose 3*F := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6)
    calc
      _ = n*(n-1)*(1728*(6*j.choose 3)) := by ring
      _ = n*(n-1)*((n-2)*F) := by rw [three,rel]
      _ = 6*n.choose 3*F := by rw [three]; ring
      _ = _ := by ring
  have cp : n.choose j*F = 1728*n*(n-1)*(n-3).choose (j-3) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.choose_pos hn0)
    calc
      _ = n.choose j*(n.choose 3*F) := by ring
      _ = 1728*n*(n-1)*(n.choose j*j.choose 3) := by rw [← id]; ring
      _ = _ := by rw [Nat.choose_mul hj0]; ring
  apply Nat.dvd_gcd
  · have d : 3 ∣ n.choose 3*F := by
      rw [← id]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 3 ∣ 1728) _) _) _
    exact (Nat.prime_three.dvd_mul.mp d).resolve_right f
  · have d : 3 ∣ n.choose j*F := by
      rw [cp]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 3 ∣ 1728) _) _) _
    exact (Nat.prime_three.dvd_mul.mp d).resolve_right f


/-- The rational cubic (29) from the index survey, in the coordinate t=2y-3. -/
theorem familyAll_thm (n j t : ℕ) (ht : 7 ≤ t) (hj0 : 3 < j) (hn0 : j ≤ n/2)
    (hn : 8*n + 9*t = t^3 + 16)
    (hj : 24*j = t*(t-1)*(t+5)) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  rcases (show (∃ x : ℕ, t = 3*x+3) ∨ (∃ x : ℕ, t = 3*x+2) ∨
      (∃ x : ℕ, t = 3*x+1) from by
        by_cases h : t % 3 = 0
        · exact .inl ⟨t/3-1, by omega⟩
        by_cases h' : t % 3 = 2
        · exact .inr (.inl ⟨t/3, by omega⟩)
        · exact .inr (.inr ⟨t/3, by omega⟩)) with ⟨x,rfl⟩ | ⟨x,rfl⟩ | ⟨x,rfl⟩
  · rw [show 3*x+3-1 = 3*x+2 by omega] at hj
    refine ⟨3,Nat.prime_three,le_rfl,familyThree_thm n j x (by omega) (by omega) ?_ ?_⟩
    · have h : 8*(n-2) + 16 = 8*n := by omega
      nlinarith
    · nlinarith
  · rw [show 3*x+2-1 = 3*x+1 by omega] at hj
    ring_nf at hj
    omega
  · rw [show 3*x+1-1 = 3*x by omega] at hj
    exact family_thm n j x (by omega) hn (by nlinarith)

end Farm699

end
