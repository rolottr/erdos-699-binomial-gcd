module

public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Tactic

/-!
# Uniform prime-divisor families for every index

This file proves two divisibility tools and several families of conditions on `(n, i, j)` under which
a prime above the index `i` divides `gcd (n.choose i) (n.choose j)`, for every index `i` at once.

* `Farm699.shape_dvd_thm` : `n.choose i ∣ n.choose j * j.choose i` for `i ≤ j` (the identity behind
  the Erdős–Szekeres bound) and `Farm699.coprime_dvd_choose_thm` : a divisor of `n.choose i` coprime
  to the gcd divides `j.choose i`.
* `Farm699.large_divisor_family_thm` : if a divisor `u` of `n.choose i` whose prime factors are all
  `≥ ℓ` exceeds `(n / 2).choose i`, then a prime `≥ ℓ` divides the gcd.
* `Farm699.lucas_witness_thm` : Lucas' theorem gives the prime `p` itself as a witness when
  `n % p = k`, `k < i < p` and `k < j % p`.

From these: prime-power rows (`n - k = p ^ c`), radical rows (a squarefree divisor `m` of `n` with
primes above `i` and `j < m`; proper divisors `m < n` of non-squarefree `n` included) and squarefree
rows (`n` squarefree without prime factor `≤ i`, the instance `m = n` of the radical rows) all carry
a prime `> i` dividing both coefficients.
-/

@[expose] public section

open Finset

namespace Farm699

/-! ## Shape divisibility -/

/-- For `i ≤ j`, `n.choose i` divides `n.choose j * j.choose i`. -/
theorem shape_dvd_thm (n i j : ℕ) (hij : i ≤ j) : n.choose i ∣ n.choose j * j.choose i := by
  rw [Nat.choose_mul hij]
  exact dvd_mul_right _ _

/-- A divisor of `n.choose i` that is coprime to `gcd (n.choose i) (n.choose j)` divides `j.choose i`
(for `i ≤ j`). -/
theorem coprime_dvd_choose_thm {n i j u : ℕ} (hij : i ≤ j) (hu : u ∣ n.choose i)
    (hc : Nat.Coprime u (Nat.gcd (n.choose i) (n.choose j))) : u ∣ j.choose i := by
  apply hc.dvd_of_dvd_mul_right
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd (dvd_mul_of_dvd_right hu _)
    (by rw [Nat.mul_comm]; exact dvd_trans hu (shape_dvd_thm n i j hij))

/-! ## The large-divisor family -/

/-- If a divisor `u` of `n.choose i`, all of whose prime factors are at least `ℓ`, exceeds
`(n / 2).choose i`, then a prime at least `ℓ` divides `gcd (n.choose i) (n.choose j)` for every
`i ≤ j ≤ n / 2`. -/
theorem large_divisor_family_thm (n i j u ℓ : ℕ) (hij : i ≤ j) (hu : u ∣ n.choose i)
    (hpr : ∀ q, Nat.Prime q → q ∣ u → ℓ ≤ q) (hlt : (n / 2).choose i < u) (hj : j ≤ n / 2) :
    ∃ p : ℕ, Nat.Prime p ∧ ℓ ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hcon
  push Not at hcon
  have hc : Nat.Coprime u (Nat.gcd (n.choose i) (n.choose j)) :=
    Nat.coprime_of_dvd (fun q hq huq => hcon q hq (hpr q hq huq))
  have h3 : u ∣ j.choose i := coprime_dvd_choose_thm hij hu hc
  have hpos : 0 < j.choose i := Nat.choose_pos hij
  have h4 : u ≤ (n / 2).choose i := le_trans (Nat.le_of_dvd hpos h3) (Nat.choose_le_choose i hj)
  omega

/-- Strict form at the index: a divisor `u` of `n.choose i` with all prime factors `> i` and
`u > (n / 2).choose i` forces a prime `> i` dividing both coefficients. -/
theorem strict_large_divisor_thm (n i j u : ℕ) (hij : i ≤ j) (hu : u ∣ n.choose i)
    (hpr : ∀ q, Nat.Prime q → q ∣ u → i < q) (hlt : (n / 2).choose i < u) (hj : j ≤ n / 2) :
    ∃ p : ℕ, Nat.Prime p ∧ i < p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  obtain ⟨p, hp, h1, h2⟩ :=
    large_divisor_family_thm n i j u (i + 1) hij hu (fun q hq huq => (hpr q hq huq)) hlt hj
  exact ⟨p, hp, Nat.lt_of_succ_le h1, h2⟩

/-! ## Prime powers inside falling factorials -/

/-- If `t ≤ j` and `t < p`, then `p ∣ j - t` exactly when `j % p = t`. -/
theorem dvd_sub_iff_mod_eq {j p t : ℕ} (hj : t ≤ j) (ht : t < p) : p ∣ j - t ↔ j % p = t := by
  constructor
  · intro h
    have : t ≡ j [MOD p] := (Nat.modEq_iff_dvd' hj).mpr h
    rw [Nat.ModEq, Nat.mod_eq_of_lt ht] at this
    exact this.symm
  · intro h
    have : t ≡ j [MOD p] := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt ht, h]
    exact (Nat.modEq_iff_dvd' hj).mp this

/-- A prime power `p ^ c` with `c ≥ 1` dividing a product `j * (j - 1) * ⋯` of `i` consecutive
integers, where `i ≤ p`, divides one of the factors. -/
theorem prime_pow_dvd_descFactorial {p c j i : ℕ} (hp : p.Prime) (hip : i ≤ p)
    (hi : i ≤ j) (hc : 0 < c) (h : p ^ c ∣ j.descFactorial i) : ∃ t < i, p ^ c ∣ j - t := by
  rw [Nat.descFactorial_eq_prod_range] at h
  have hA : ∀ t ∈ Finset.range i, t ≠ j % p → ¬ p ∣ j - t := by
    intro t ht hne hpt
    have htj : t ≤ j := le_trans (le_of_lt (Finset.mem_range.mp ht)) hi
    have htp : t < p := lt_of_lt_of_le (Finset.mem_range.mp ht) hip
    rw [(dvd_sub_iff_mod_eq htj htp).mp hpt] at hne
    exact hne rfl
  by_cases hti : j % p < i
  · refine ⟨j % p, hti, ?_⟩
    have hmem : j % p ∈ Finset.range i := Finset.mem_range.mpr hti
    have hcop : Nat.Coprime (p ^ c) (((Finset.range i).erase (j % p)).prod (fun t => j - t)) :=
      Nat.coprime_of_dvd (fun q hq hqp =>
        (Prime.dvd_finsetProd_iff (Nat.Prime.prime hq) (fun t => j - t)).not.mpr
          (fun ⟨t, ht, hpt⟩ =>
            hA t ((Finset.mem_erase.mp ht).2) (Finset.mem_erase.mp ht).1
              (Nat.prime_eq_prime_of_dvd_pow hq hp hqp ▸ hpt)))
    have hd : p ^ c ∣ (j - j % p) * ((Finset.range i).erase (j % p)).prod (fun t => j - t) := by
      rw [Finset.mul_prod_erase (Finset.range i) (fun t => j - t) hmem]
      exact h
    exact hcop.dvd_of_dvd_mul_right hd
  · exfalso
    have hd : p ∣ j.descFactorial i := by
      obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ c by omega)
      rw [pow_succ'] at h
      rw [Nat.descFactorial_eq_prod_range]
      exact (dvd_mul_right p _).trans h
    rw [Nat.descFactorial_eq_prod_range] at hd
    obtain ⟨t, ht, hpt⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime hp) (fun t => j - t)).mp hd
    have hti' : t < i := Finset.mem_range.mp ht
    exact hA t ht (by omega) hpt

/-- A prime dividing a positive power of a prime equals that prime. -/
theorem prime_eq_of_dvd_pow_of_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {c : ℕ}
    (h : q ∣ p ^ c) : q = p := Nat.prime_eq_prime_of_dvd_pow hq hp h

/-- If `q` is a prime above `i` dividing `n`, then `q` divides `n.choose i` (for `i ≥ 1`). -/
theorem dvd_choose_of_dvd {n i q : ℕ} (hq : q.Prime) (hqi : i < q) (hi : 1 ≤ i) (hqn : q ∣ n) :
    q ∣ n.choose i := by
  have hcq : ¬ q ∣ Nat.factorial i := fun h => (by have := (Nat.Prime.dvd_factorial hq).mp h; omega)
  have hf : q ^ 1 ∣ Nat.factorial i * n.choose i := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
      ← Finset.mul_prod_erase (Finset.range i) (fun t => n - t)
        (Finset.mem_range.mpr (show (0 : ℕ) < i by omega)), Nat.sub_zero, pow_one]
    exact dvd_mul_of_dvd_left hqn _
  have := (Nat.Coprime.dvd_mul_left (Nat.Prime.coprime_pow_of_not_dvd hq hcq).symm).mp hf
  simpa using this

/-- If `q` is a prime dividing `n` but not `j` (with `1 ≤ j`), then `q` divides `n.choose j`. -/
theorem dvd_choose_of_dvd_of_not_dvd {n j q : ℕ} (hq : q.Prime) (hj : 1 ≤ j)
    (hqn : q ∣ n) (hqj : ¬ q ∣ j) : q ∣ n.choose j := by
  have h := Nat.choose_mul (n := n) (k := j) (s := 1) (by omega)
  have h1 : j.choose 1 = j := Nat.choose_one_right j
  have h2 : n.choose 1 = n := Nat.choose_one_right n
  rw [h1, h2] at h
  have hq' : q ∣ n.choose j * j := by
    rw [h]
    exact dvd_mul_of_dvd_left hqn _
  rcases (Nat.Prime.dvd_mul hq).mp hq' with h | h
  · exact h
  · exact absurd h hqj

/-- **Prime-power rows.** If one of `n, n - 1, …, n - i + 1` is a prime power `p ^ c` with `p > i`,
then a prime `> i` divides both `n.choose i` and `n.choose j` for every `i < j ≤ n / 2`. -/
theorem prime_power_family_thm (n i j k p c : ℕ) (hij : i < j) (hj : j ≤ n / 2)
    (hk : k < i) (hpn : n - k = p ^ c) (hp : p.Prime) (hip : i < p) (hc : 0 < c) :
    ∃ q : ℕ, q.Prime ∧ i < q ∧ q ∣ Nat.gcd (n.choose i) (n.choose j) := by
  have hcp : ¬ p ∣ Nat.factorial i := fun h => (by have := (Nat.Prime.dvd_factorial hp).mp h; omega)
  have hfc : Nat.Coprime (p ^ c) (Nat.factorial i) := (Nat.Prime.coprime_pow_of_not_dvd hp hcp).symm
  -- p ^ c divides n.choose i
  have hpf : p ^ c ∣ n.choose i := by
    apply (Nat.Coprime.dvd_mul_left hfc).mp
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
      ← Finset.mul_prod_erase (Finset.range i) (fun t => n - t)
        (Finset.mem_range.mpr (show k < i by omega)), ← hpn]
    exact dvd_mul_of_dvd_left (dvd_refl _) _
  by_contra hcon
  push Not at hcon
  have hcop : Nat.Coprime (p ^ c) (Nat.gcd (n.choose i) (n.choose j)) :=
    Nat.coprime_of_dvd (fun q hq hqp hqg =>
      hcon q hq (prime_eq_of_dvd_pow_of_prime hp hq hqp ▸ hip) hqg)
  have h3 : p ^ c ∣ j.choose i := coprime_dvd_choose_thm (by omega) hpf hcop
  have h4 : p ^ c ∣ j.descFactorial i := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact dvd_mul_of_dvd_right h3 _
  obtain ⟨t, ht, hpt⟩ := prime_pow_dvd_descFactorial (p := p) (c := c) (j := j) (i := i) hp (by omega) (by omega) hc h4
  have h1 : j - t < p ^ c := by omega
  have h2 : j - t = 0 := Nat.eq_zero_of_dvd_of_lt hpt h1
  omega

/-! ## Lucas' theorem as a witness -/

/-- **Lucas witness.** If `p` is a prime above `i` with `n % p = k < i`, and the last base-`p`
digit of `j` exceeds `k`, then `p` divides both `n.choose i` and `n.choose j`. -/
theorem lucas_witness_thm (n i j k p : ℕ) (hp : p.Prime) (hip : i < p) (hk : k < i)
    (hn : n % p = k) (hj : k < j % p) : p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  have fact : Fact p.Prime := ⟨hp⟩
  have h1 : n.choose i ≡ 0 [MOD p] := by
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := i) (p := p)
    rw [hn, Nat.mod_eq_of_lt hip, Nat.choose_eq_zero_of_lt (by omega : k < i)] at h
    simpa using h
  have h2 : n.choose j ≡ 0 [MOD p] := by
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := j) (p := p)
    rw [hn, Nat.choose_eq_zero_of_lt (by omega : k < j % p)] at h
    simpa using h
  exact Nat.dvd_gcd (Nat.modEq_zero_iff_dvd.mp h1) (Nat.modEq_zero_iff_dvd.mp h2)

/-! ## Radical rows and squarefree rows -/

/-- A squarefree `m` whose prime divisors all divide `j` divides `j` (for `j ≠ 0`). -/
theorem squarefree_dvd_of_primes_dvd {m j : ℕ} (hm : Squarefree m) (hj : j ≠ 0)
    (h : ∀ q, Nat.Prime q → q ∣ m → q ∣ j) : m ∣ j := by
  have hr : m = m.primeFactors.prod (fun q => q) := by
    refine (Nat.Squarefree.ext_iff hm (Nat.squarefree_prod_primeFactors m)).mpr ?_
    intro q hq
    constructor
    · intro hqm
      have hm0 : m ≠ 0 := hm.ne_zero
      have hmem : q ∈ m.primeFactors := (Nat.mem_primeFactors).mpr ⟨hq, hqm, hm0⟩
      exact Finset.dvd_prod_of_mem (fun q => q) hmem
    · intro hqp
      obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime hq) (fun q => q)).mp hqp
      obtain ⟨hrq, hrm, -⟩ := (Nat.mem_primeFactors).mp hr
      exact ((Nat.dvd_prime hrq).mp hqr).resolve_left (Nat.Prime.ne_one hq) ▸ hrm
  rw [hr, Nat.prod_primeFactors_dvd_iff hj]
  intro q hq
  obtain ⟨hq', hqm, -⟩ := (Nat.mem_primeFactors).mp hq
  exact (Nat.mem_primeFactors).mpr ⟨hq', h q hq' hqm, hj⟩

/-- **Radical rows.** If `m` is a squarefree divisor of `n`, all of whose primes exceed `i`, and
`i < j < m`, then a prime `> i` divides both `n.choose i` and `n.choose j`. Proper divisors are
covered: for `i = 1`, `n = 12` and `m = 6` every `j` with `1 < j < 6` is settled although `n` is not squarefree. -/
theorem radical_family_thm (n i j m : ℕ) (hi : 1 ≤ i) (hij : i < j)
    (hm : Squarefree m) (hmn : m ∣ n) (hpr : ∀ q, Nat.Prime q → q ∣ m → i < q)
    (hjm : j < m) : ∃ p : ℕ, Nat.Prime p ∧ i < p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_cases hex : ∃ q, Nat.Prime q ∧ q ∣ m ∧ ¬ q ∣ j
  · obtain ⟨q, hq, hqm, hqj⟩ := hex
    refine ⟨q, hq, hpr q hq hqm, Nat.dvd_gcd ?_ ?_⟩
    · exact dvd_choose_of_dvd hq (hpr q hq hqm) hi (hqm.trans hmn)
    · exact dvd_choose_of_dvd_of_not_dvd hq (by omega) (hqm.trans hmn) hqj
  · push Not at hex
    have hmv : m ∣ j := squarefree_dvd_of_primes_dvd hm (by omega) (fun q hq hqm => hex q hq hqm)
    have : m ≤ j := Nat.le_of_dvd (by omega) hmv
    omega

/-- **Squarefree rows.** If `n` is squarefree and has no prime factor `≤ i`, then a prime `> i`
divides both `n.choose i` and `n.choose j` for every `i < j ≤ n / 2` (the instance `m = n` of the
radical rows, where `j ≤ n / 2 < n`). -/
theorem squarefree_family_thm (n i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n / 2)
    (hsq : Squarefree n) (hpr : ∀ q, Nat.Prime q → q ∣ n → i < q) :
    ∃ p : ℕ, Nat.Prime p ∧ i < p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  radical_family_thm n i j n hi hij hsq dvd_rfl hpr (by omega)

end Farm699

end
