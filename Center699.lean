module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Farm699
set_option maxHeartbeats 1600000

theorem closeCenter (S d X Y : ℤ)
    (hs : 1000000 ≤ S) (he : ∃ t : ℤ, S = 4*t+2)
    (hd : ∃ t : ℤ, d = 2*t)
    (hx : (S+1)*X = 3*(d^2-1))
    (hy : S*Y = (X-9)*d)
    (gap : 10000*d^6 ≤ (S+2)^5) : False := by
  have sp : 0 < S := by omega
  have xp : 0 ≤ X := by
    by_contra! h
    have m : X ≤ -1 := by omega
    nlinarith [mul_le_mul_of_nonneg_left m (by omega : 0 ≤ S+1),sq_nonneg d]
  have xne : X ≠ 9 := by
    rintro rfl
    obtain ⟨a,ha⟩ := he
    obtain ⟨v,hv⟩ := hd
    rw [ha,hv] at hx
    ring_nf at hx
    omega
  let Z := 3*d*Y-X*(X-9)
  let W := 3*Y^2-(X-12)*Z
  have hz : S*Z = (X-9)*(X+3) := by
    dsimp [Z]
    linear_combination 3*d*hy - (X-9)*hx
  have hw : S*W = (X-9)*(Z+36) := by
    dsimp [W]
    have defz : Z = 3*d*Y-X*(X-9) := rfl
    linear_combination 3*Y*hy - (X-12)*hz - (X-9)*defz
  have key : S^2*W = (X-9)^2*(X+3) + 36*S*(X-9) := by
    linear_combination S*hw + (X-9)*hz
  have zp : -36 < Z := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h sp.le, sq_nonneg (X-3)]
  have wn : W ≠ 0 := by
    intro e
    rw [e,mul_zero] at hw
    exact (mul_ne_zero (sub_ne_zero.mpr xne) (by omega : Z+36 ≠ 0)) hw.symm
  have bound : 10*X^3 ≤ S^2 := by
    have a : S*X ≤ 3*d^2 := by nlinarith
    have m := pow_le_pow_left₀ (mul_nonneg sp.le xp) a 3
    have w := pow_le_pow_left₀ (by omega : 0 ≤ S+2) (by omega : S+2 ≤ 2*S) 5
    apply le_of_mul_le_mul_left _ (pow_pos sp 3)
    nlinarith only [m,w,gap,pow_nonneg sp.le 5]
  have xs : 72*X ≤ S := by
    by_contra! h
    have t := pow_lt_pow_left₀ h sp.le (by decide : 3 ≠ 0)
    nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg S)]
  rcases (show W ≤ -1 ∨ W ≥ 1 by omega) with neg | pos
  · have l := mul_le_mul_of_nonneg_left neg (sq_nonneg S)
    nlinarith only [l,key,mul_nonneg (sq_nonneg (X-9)) (show 0 ≤ X+3 by omega),
      mul_nonneg sp.le xp,mul_le_mul_of_nonneg_left hs sp.le,sp]
  · have g := mul_le_mul_of_nonneg_left pos (sq_nonneg S)
    have u : (X-9)^2*(X+3) ≤ X^3 + 300 := by nlinarith [sq_nonneg (X-1)]
    nlinarith only [g,u,key,bound,mul_le_mul_of_nonneg_left xs sp.le,sq_nonneg S,hs,mul_le_mul_of_nonneg_left hs sp.le]

theorem extract {m n j L : ℕ} (hm : ¬2 ∣ m) (hm3 : m ∣ 3*n.choose 3)
    (hj : m ∣ L*n.choose j)
    (bad : ¬∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    m ∣ 3*L := by
  have cop : m.Coprime (Nat.gcd (n.choose 3) (n.choose j)) := by
    apply Nat.coprime_of_dvd
    intro p hp dp g
    have ne : p ≠ 2 := by rintro rfl; exact hm dp
    exact bad ⟨p,hp,by have := hp.two_le; omega,g⟩
  apply cop.dvd_of_dvd_mul_right
  rw [← Nat.gcd_mul_left]
  refine Nat.dvd_gcd ?_ ?_
  · rw [mul_comm 3 L, mul_assoc]
    exact dvd_mul_of_dvd_right hm3 L
  · rw [mul_assoc]
    exact dvd_mul_of_dvd_right hj 3

theorem eq3 (n : ℕ) : 6*n.choose 3 = n*(n-1)*(n-2) := by
  rw [show (6:ℕ) = Nat.factorial 3 by decide, ← Nat.descFactorial_eq_factorial_mul_choose]
  simp [Nat.descFactorial]
  ring

theorem eq2 (n : ℕ) : 2*n.choose 2 = n*(n-1) := by
  change Nat.factorial 2 * n.choose 2 = _
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  simp [Nat.descFactorial]
  ring

theorem getThree {n j Q : ℕ} (h : 3 ≤ j) (hq : Q ∣ 3*n.choose 3) :
    Q ∣ j*(j-1)*(j-2)*n.choose j := by
  rw [← eq3, mul_assoc, mul_comm (j.choose 3), Nat.choose_mul h]
  rw [show (6:ℕ) = 2*3 by decide, ← mul_assoc, mul_assoc 2 3]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq 2) _

theorem getTwo {n j : ℕ} (h : 2 ≤ j) :
    n-1 ∣ j*(j-1)*n.choose j := by
  rw [← eq2, mul_assoc, mul_comm (j.choose 2), Nat.choose_mul h, ← mul_assoc, eq2]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem forInt (n j t l a b : ℤ)
    (hn : 1000002 ≤ n) (h4 : ∃ c : ℤ, n=4*c) (ht : n-2=2*t)
    (hl : 3*(j*(j-1))=(n-1)*l)
    (ha : 3*(j*(j-1)*(j-2))=(n-1)*t*a)
    (hb : 3*((n-j)*(n-j-1)*(n-j-2))=(n-1)*t*b)
    (gap : 10000*(n-2*j)^6 ≤ n^5) : False := by
  let X := 3*(n+1-4*j)+4*l
  let Y := 2*(b-a)-9*(n-2*j)
  obtain ⟨c, hc⟩ := h4
  have hx : (n-2+1)*X=3*((n-2*j)^2-1) := by
    dsimp [X]
    linear_combination -4*hl
  have hy : (n-2)*Y=(X-9)*(n-2*j) := by
    apply mul_left_cancel₀ (by omega : n-1 ≠ 0)
    dsimp [Y]
    linear_combination 4*ha - 4*hb + 2*(n-1)*(b-a)*ht - (n-2*j)*hx
  exact closeCenter (n-2) (n-2*j) X Y (by omega) ⟨c-1,by omega⟩
    ⟨2*c-j,by omega⟩ hx hy (by rw [sub_add_cancel]; exact gap)

/-- At index 3 near the center, all sufficiently large multiples of four work. -/
theorem center_thm (n j : ℕ) (hn : 1000002 ≤ n) (hj : 3 < j) (h2 : j ≤ n/2)
    (h4 : 4 ∣ n) (gap : 10000*(n-2*j)^6 ≤ n^5) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  by_contra bad
  let t := (n-2)/2
  have ht : n-2 = 2*t := by dsimp [t]; omega
  have ho : ¬2 ∣ (n-1)*t := by
    intro dvd
    rcases Nat.prime_two.dvd_mul.mp dvd with a|a <;> omega
  have hq : (n-1)*t ∣ 3*n.choose 3 := by
    refine ⟨n,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [← mul_assoc, show (2:ℕ)*3 = 6 by decide, eq3, ht]
    ring
  have hd : n-1 ∣ 3*n.choose 3 := dvd_trans (dvd_mul_right _ t) hq
  obtain ⟨l,hl⟩ := extract (by omega : ¬2 ∣ n-1) hd (getTwo (by omega : 2 ≤ j)) bad
  obtain ⟨a,ha⟩ := extract ho hq (getThree (by omega : 3 ≤ j) hq) bad
  have ref := getThree (by omega : 3 ≤ n-j) hq
  rw [Nat.choose_symm (by omega : j ≤ n)] at ref
  obtain ⟨b,hb⟩ := extract ho hq ref bad
  obtain ⟨c,hc⟩ := h4
  apply forInt n j t l a b (by omega) ⟨c,by omega⟩ (by omega)
  · zify [show 1 ≤ n by omega, show 1 ≤ j by omega] at hl
    exact hl
  · zify [show 1 ≤ n by omega, show 1 ≤ j by omega, show 2 ≤ j by omega] at ha
    exact ha
  · zify [show 1 ≤ n by omega, show j ≤ n by omega, show 1 ≤ n-j by omega,
          show 2 ≤ n-j by omega] at hb
    exact hb
  · have eq : (n:ℤ)-2*j = ((n-2*j : ℕ) : ℤ) := by omega
    rw [eq]
    exact_mod_cast gap

theorem getOne {n j : ℕ} (h : 1 ≤ j) :
    n ∣ j*n.choose j := by
  have t := Nat.choose_mul (n:=n) h
  rw [Nat.choose_one_right, Nat.choose_one_right] at t
  rw [mul_comm, t]
  exact dvd_mul_right _ _

theorem tiny (x m : ℤ) (hm : 27 < m) (h1 : 0 < m*x) (h2 : m*x ≤ 27) : False := by
  have hx : 1 ≤ x := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ m) (by omega : x ≤ 0)]
  nlinarith

/-- All large rows outside the multiples of four, with no restriction on the gap. -/
theorem offFour_thm (n j : ℕ) (hn : 30 ≤ n) (hj : 3 < j) (h2 : j ≤ n/2)
    (h4 : ¬4 ∣ n) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  by_contra bad
  by_cases even : 2 ∣ n
  · obtain ⟨m, hm⟩ := even
    have mul : 3*n.choose 3 = m*(n-1)*(n-2) := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rw [← mul_assoc, show (2:ℕ)*3 = 6 by decide, eq3, hm]
      ring
    have dm : m ∣ 3*n.choose 3 := by rw [mul]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have dd : n-1 ∣ 3*n.choose 3 := by rw [mul]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have dj := dvd_trans (show m ∣ n from ⟨2,by omega⟩) (getOne (by omega : 1 ≤ j))
    obtain ⟨c,hc⟩ := extract (by omega : ¬2 ∣ m) dm dj bad
    obtain ⟨a,ha⟩ := extract (by omega : ¬2 ∣ n-1) dd (getTwo (by omega : 2 ≤ j)) bad
    have e : 6*j=c*n := by rw [hm]; nlinarith
    have c0 : 1 ≤ c := by
      by_contra! h
      rw [show c=0 by omega, zero_mul] at e
      omega
    have c3 : c ≤ 3 := by
      by_contra! h
      have := Nat.mul_le_mul_right n (show 4 ≤ c by omega)
      omega
    zify [show 1 ≤ j by omega,show 1 ≤ n by omega] at ha
    zify at e
    let x := 3*(c:ℤ)*(c*n+c-6)-36*a
    have key : ((n:ℤ)-1)*x=3*(c:ℤ)*(6-c) := by
      dsimp [x]
      linear_combination 36*ha - 3*(6*(j:ℤ)+c*n-6)*e
    apply tiny x (n-1) (by omega) <;> rw [key]
    · exact mul_pos (by omega) (by omega)
    · nlinarith [sq_nonneg ((c:ℤ)-3)]
  · obtain ⟨r,hr⟩ : 2 ∣ n-1 := by omega
    have mul : 3*n.choose 3 = n*r*(n-2) := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rw [← mul_assoc, show (2:ℕ)*3 = 6 by decide, eq3, hr]
      ring
    have dn : n ∣ 3*n.choose 3 := by rw [mul]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have dq : n-2 ∣ 3*n.choose 3 := by rw [mul]; exact dvd_mul_left _ _
    obtain ⟨c,hc⟩ := extract even dn (getOne (by omega : 1 ≤ j)) bad
    have c1 : c=1 := by
      rcases (show c=0 ∨ c=1 ∨ c≥2 by omega) with z|o|t
      · rw [z] at hc; omega
      · exact o
      · have := Nat.mul_le_mul_left n t
        omega
    rw [c1,mul_one] at hc
    obtain ⟨a,ha⟩ := extract (by omega : ¬2 ∣ n-2) dq (getThree (by omega : 3 ≤ j) dq) bad
    zify [show 1 ≤ j by omega,show 2 ≤ j by omega, show 2 ≤ n by omega] at ha
    zify at hc
    let x := 9*(a:ℤ)-(9*(j:ℤ)^2-21*j+4)
    have key : ((n:ℤ)-2)*x=8 := by
      dsimp [x]
      linear_combination -9*ha + (9*(j:ℤ)^2-21*j+4)*hc
    exact tiny x (n-2) (by omega) (by omega) (by omega)

/-- Near the center for all sufficiently large n. -/
theorem centerAll_thm (n j : ℕ) (hn : 1000002 ≤ n) (hj : 3 < j) (h2 : j ≤ n/2)
    (gap : 10000*(n-2*j)^6 ≤ n^5) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  by_cases h4 : 4 ∣ n
  · exact center_thm n j hn hj h2 h4 gap
  · exact offFour_thm n j (by omega) hj h2 h4

end Farm699

end
