# Uniform Prime-Divisor Families, Index-3 Covered Families and Exact Upstream Reductions for Erdős Problem #699

**Version 0.3.1** (Lean and Mathlib `v4.37.0`, Lean's module system; metadata and documentation revision over `v0.3.0` with all `.lean` files, `comparator.json`, `lake-manifest.json`, `lean-toolchain`, `verify.sh`, and `scripts/` byte-identical to `v0.3.0`; the eleven theorems of version 0.2.0 and thirteen theorems of version 0.3.0 are stated in `Challenge.lean` and declared in `Solution.lean` for registry comparison). The full Erdős–Szekeres conjecture of [Erdős Problem #699](https://www.erdosproblems.com/699) (`Erdos699.erdos_699`, asking whether every $1 \le i < j \le n/2$ admits a prime $p \ge i$ dividing $\gcd\bigl(\binom{n}{i}, \binom{n}{j}\bigr)$) and its strict strengthening (`Erdos699.erdos_szekeres_strengthening`) remain **open**. The large-$n$ regime $j^2 < n$ (`Erdos699.erdos_699.variants.of_sq_lt`) is already known classically (Erdős–Szekeres 1978) and formalized in Lean 4 (`Paulee314/erdos699-lean`, `PALOMAR-2026-10-27-000020`).

This repository proves and formalizes in Lean 4 (8 kernel-replayed modules, 24 compared theorems — 7 index-3 results and 4 upstream bridge results from version 0.2.0, where `Farm699.offFour` is a separate, self-contained proof of a case already implied by E. Jongsma's published Lean 4 theorems `PALOMAR-2026-12-14-000063`, plus 13 theorems added in version 0.3.0 —, standard axioms only, zero `sorry`/`admit`/`native_decide` outside the 24 statement holes of `Challenge.lean`; the 24 public names are declared in `Solution.lean` over their `*_thm` backing theorems) uniform prime-divisor criteria for every index (both full-row and pair-level criteria) and new rows at index $i = 3$ (see **Version 0.3.0** below), as well as the following explicit covered families at index $i = 3$ together with exact logical reductions wired byte-for-byte against [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjectures/ErdosProblems/699.lean):

1. **Central band at $i = 3$ (`Farm699.center`, `Farm699.centerAll`):** for every $n \ge 1{,}000{,}002$ and $3 < j \le \lfloor n/2 \rfloor$ satisfying $10000\,(n - 2j)^6 \le n^5$ (width $\asymp n^{5/6}$ around the center $n/2$), there exists a prime $p \ge 3$ dividing $\gcd\bigl(\binom{n}{3}, \binom{n}{j}\bigr)$.
2. **Rational cubic family at $i = 3$ (`Farm699.familyAll`, `Farm699.family`, `Farm699.familyThree`):** for every $t \ge 7$, $3 < j \le \lfloor n/2 \rfloor$ with $8n + 9t = t^3 + 16$ and $24j = t(t-1)(t+5)$, there exists a prime $p \ge 3$ dividing $\gcd\bigl(\binom{n}{3}, \binom{n}{j}\bigr)$ (with $t \equiv 2 \pmod 3$ empty by modular arithmetic, $t = 3x + 3$ resolved directly by $p = 3$, and $t = 3x + 1$ resolved by showing $n \equiv 1 \pmod 9$ cannot be a power of $2$).
3. **Off-four rows at $i = 3$ (`Farm699.offFour`):** for every $n \ge 30$ with $4 \nmid n$ and $3 < j \le \lfloor n/2 \rfloor$, there exists a prime $p \ge 3$ dividing $\gcd\bigl(\binom{n}{3}, \binom{n}{j}\bigr)$ (a separate, self-contained proof of a previously covered case implied by E. Jongsma's `PALOMAR-2026-12-14-000063`).
4. **Exact upstream reductions (`Farm699.exact_reduction`, `Farm699.variant_reduction`, `Farm699.covered_case`, `Farm699.goal_bridge`, `Farm699.split`):** proves `Original ↔ Large ∧ Remainder` and `Large ↔ HighRemainder`, isolating the remaining $n \le j^2$ and uncovered $(n, i, j)$ cases directly against the verbatim upstream propositions `Original` (`Erdos699.erdos_699`) and `Large` (`Erdos699.erdos_699.variants.of_sq_lt`).

**Author:** Nicolas Fernando Martini ([@rolottr](https://github.com/rolottr))  

## Version 0.3.0: uniform families for every index, and new rows at index 3

Two new modules, `Uniform.lean` and `I3Families.lean`, add thirteen theorems (statements in `Challenge.lean`, proofs in `Solution.lean` from their `*_thm` backing theorems). Write `C(n,k)` for `n.choose k` and `g(n,i,j)` for `gcd (C(n,i), C(n,j))`. Every earlier theorem, and every earlier Lean file, is unchanged.

**Uniform families, valid for every index `i` (`Uniform.lean`):**

| Theorem | Statement |
|---|---|
| `Farm699.shape_dvd` | for `i ≤ j`, `C(n,i) ∣ C(n,j) * C(j,i)` (the identity behind the Erdős–Szekeres bound) |
| `Farm699.coprime_dvd_choose` | a divisor of `C(n,i)` coprime to `g(n,i,j)` divides `C(j,i)` |
| `Farm699.large_divisor_family` | if a divisor `u` of `C(n,i)`, all of whose primes are `≥ ℓ`, exceeds `C(n/2,i)`, then a prime `≥ ℓ` divides `g(n,i,j)` for every `i ≤ j ≤ n/2` |
| `Farm699.strict_large_divisor` | the same with all primes of `u` above `i`: a prime `> i` divides `g(n,i,j)` |
| `Farm699.prime_power_family` | if one of `n, n − 1, …, n − i + 1` is a prime power `p^c` with `p > i`, then a prime `> i` divides `g(n,i,j)` for every `i < j ≤ n/2` |
| `Farm699.lucas_witness` | **pair-level criterion** (unrestricted lemma): `p` prime, `n % p = k`, `k < i < p`, `k < j % p`: the prime `p` itself divides `g(n,i,j)` (direct corollary of Lucas' theorem via Mathlib); for Erdős #699, apply with in-range `1 ≤ i < j ≤ n/2` (in particular `j ≤ n`; see zero-convention note below) |
| `Farm699.radical_family` | **pair-level criterion** (unrestricted lemma): `m` squarefree, `m ∣ n`, all primes of `m` above `i`, `i < j < m`: a prime `> i` divides `g(n,i,j)`; proper divisors `m < n` of non-squarefree `n` are covered (for example `n = 12`, `m = 6`, `i = 1`, `2 ≤ j ≤ 5`); for Erdős #699, apply with `0 < n` and `1 ≤ i < j ≤ n/2` with `j < m` (see zero-convention note below) |
| `Farm699.squarefree_family` | **full-row criterion** (the `m = n` instance of `radical_family` on `1 ≤ i < j ≤ n/2`): `n` squarefree with no prime factor `≤ i`, a prime `> i` divides `g(n,i,j)` for every `i < j ≤ n/2` |

**Full-row vs. pair-level criteria.** Among the five strict (`p > i`) criteria of `Uniform.lean`, `strict_large_divisor`, `prime_power_family`, and `squarefree_family` (along with the `p ≥ ℓ` criterion `large_divisor_family`) are **full-row** sufficient conditions on `n` (and, for the large-divisor criteria, on a divisor `u` of `C(n,i)`): once their hypotheses hold for `(n, i)`, they give a common prime divisor for *every* `j` in the row with `i < j ≤ n/2` (or `i ≤ j ≤ n/2`). By contrast, `lucas_witness` and `radical_family` are **pair-level** criteria for individual triples `(n, i, j)`: `lucas_witness` depends on `j % p`, and `radical_family` requires `j < m`. For example, at `n = 10` and `i = 3`, both `lucas_witness` (`p = 5`, `k = 0`) and `radical_family` (`m = 5`) apply at `j = 4` (giving `p = 5 > 3`), whereas at `j = 5`, `gcd(C(10,3), C(10,5)) = gcd(120, 252) = 12` has no prime divisor `> 3`. None of these criteria closes the conjecture or its strict strengthening `Erdos699.erdos_szekeres_strengthening`.

**Domain and Lean zero-convention notes for `radical_family` and `lucas_witness`.** In Lean and Mathlib, `Nat.choose n k = 0` whenever `k > n` (and `m ∣ 0` holds for every natural number `m`). Because `radical_family` and `lucas_witness` are proved as unrestricted lemmas without redundant upper-bound hypotheses:
- `Farm699.radical_family` also holds vacuously at `n = 0` (for example `n = 0`, `i = 1`, `j = 2`, `m = 3`, where `3 ∣ 0` and `C(0,1) = C(0,2) = 0`, so every prime `p > 1` divides `gcd(0,0) = 0`). When applying `Farm699.radical_family` as a criterion for Erdős Problem #699, the intended in-range hypotheses are **`0 < n` and `1 ≤ i < j ≤ n/2` with `j < m`**.
- `Farm699.lucas_witness` also permits `j > n` even for positive `n` (for example `n = 5`, `i = 2`, `j = 6`, `p = 5`, `k = 0`, where `C(5,6) = 0` and `gcd(C(5,2), 0) = C(5,2) = 10`, so the conclusion only tests divisibility of `C(n,i)`). When applying `Farm699.lucas_witness` to Erdős Problem #699, the intended in-range hypotheses are **`1 ≤ i < j ≤ n/2`** (in particular `0 < n` and `j ≤ n`).

**New rows at index 3 (`I3Families.lean`):**

| Theorem | Statement |
|---|---|
| `Farm699.three_power_row` | `n = 3^b + 1` with `b ≥ 1`: `3` divides `g(n,3,j)` for every `4 ≤ j ≤ n/2` |
| `Farm699.prime_power_row` | `n − 1 = p^c` with `p` prime, `c ≥ 1`, `n ≥ 10`: a prime `≥ 3` divides `g(n,3,j)` for every `4 ≤ j ≤ n/2` |
| `Farm699.odd_part_row` | if `u` is odd, `u * 2^k = C(n,3)` and `C(n/2,3) < u`, then a prime `≥ 3` divides `g(n,3,j)` (general odd-part criterion; separate from `CoveredMore`) |
| `Farm699.off_sixteen` | `n ≥ 8`, `4 ∣ n`, `16 ∤ n`: a prime `≥ 3` divides `g(n,3,j)` (separate proof of a case implied by Jongsma's `PALOMAR-2026-12-14-000063`) |
| `Farm699.covered_more` | the earlier covered cases of `Bridge.lean` (`Covered`) together with specifically the `off_sixteen` and `prime_power_row` additions: `Common n 3 j` (does **not** include the general `odd_part_row` criterion; e.g., at `n = 22, j = 4` the odd part of `C(22,3)` is `385 > 165 = C(11,3)` while `CoveredMore 22 4` does not hold) |

Proof idea. `coprime_dvd_choose` follows from `shape_dvd` and coprimality; `large_divisor_family` from `u ∣ C(j,i) ≤ C(n/2,i) < u`; `prime_power_family` from `p^c ∣ C(n,i)`, then `p^c ∣ C(j,i)`, then `p^c ∣ j − t` for some `t < i` (a prime power dividing a product of `i ≤ p` consecutive integers divides one factor), which contradicts `0 < j − t ≤ n/2 < p^c`; `radical_family` (and its instance `squarefree_family`) from `j * C(n,j) = n * C(n−1,j−1)`: a prime of `m` that does not divide `j` divides both coefficients, and if every prime of the squarefree `m` divides `j` then `m ∣ j`, contradicting `j < m`. For `three_power_row`, `v₃(C(3^b+1,3)) = b − 1`, so `3^b ∣ j(j−1)(j−2)` if `3` did not divide the gcd, forcing `j ≤ 2` or `j ≥ 3^b > n/2`. For `off_sixteen`, `C(2m,3) = 8 C(m,3) + 2m(m−1)` and `16 ∤ n` implies `16 ∤ C(n,3)`, so the odd part of `C(n,3)` exceeds `C(n/2,3)` and `odd_part_row` applies; `prime_power_row` combines `prime_power_family` (`p ≥ 5`), `three_power_row` (`p = 3`) and, for `p = 2`, `offFour` (`n ≥ 30`) with the single remaining row `n = 17` decided.

Positioning. `off_sixteen` is implied by the published Lean theorems of Jongsma (`32 ∤ n` for `2j + 2 ≤ n` plus the boundary theorem, see **Prior work**); it is included only as an instance of `odd_part_row`. The case `i = 3` is **not** closed: rows in which a large power of two divides `n` and `n − 1` is not a prime power remain open, as does the full conjecture. No earlier public Lean 4 formalization of the uniform families (`large_divisor_family`, `prime_power_family`, `lucas_witness`, `radical_family`, `squarefree_family`), of `three_power_row`, `prime_power_row` or `odd_part_row` was found on 24 December 2026 in the sources checked (erdosproblems.com, erdosproblems.ai, erdosproblemaday.com, google-deepmind/formal-conjectures issues and pull requests, BoltonBailey/formal-conjectures-ai-review, the Palomar Registry, GitHub, Zenodo, arXiv and OEIS); this was not a full literature search. Alongside the Lean proofs, the statements were checked by an exact small-case script (`n ≤ 240`, `i ≤ 16` with uncapped `j ≤ n/2` sweeps and proper-divisor `radical_family` witnesses, Kummer carry valuations cross-checked against Legendre's formula, and 24 planted mathematical and verification-log failure controls rejected by its self-test); the Lean kernel checks are the proof.

Verification of version 0.3.0: `./verify.sh` (now expecting `24` statement holes in `Challenge.lean`, building the eight local modules, kernel-replaying them and auditing the 24 public and 24 backing theorems), `lake comparator --config comparator.json` ("Your solution is okay!" on the 24 named theorems), and a second-kernel dry run (Lean export with the compared-theorem list; `con-ron --verified` accepts the `Solution` export, `nanoda_bin` exits 0).
**Upstream propositions:** `Original` (`Erdos699.erdos_699`) and `Large` (`Erdos699.erdos_699.variants.of_sq_lt`) extracted verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjectures/ErdosProblems/699.lean) at commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35` (identical file blob to commit `052e41081fc7cd924311c33dbde51b56b2d6dd40`, SHA-256 `3e3907f66fd0b70a94e6ae91858700b72703e9f28fb7e6faa135a6a177219e6d`)  
**Prior work note (checked 20 December 2026; the $i = 3$ results of Jongsma, Lee and Shaik were compared statement by statement on 21 December 2026):** Erdős–Szekeres (1978) posed Problem #699 and proved the $j^2 < n$ region (`erdos_699.variants.of_sq_lt`, formalized in Lean 4 in `Paulee314/erdos699-lean` / `PALOMAR-2026-10-27-000020`). Several 2026 public works address other partial regimes of #699, including $i = 3$ divisibility restrictions ($4 \nmid n$ in `Beltran12138/erdos-699-i3` and `manebimus/erdos-699-i3`; $32 \nmid n$ for $2j + 2 \le n$ and near-central bands for $i \ge 24$ in `dionyziuz/erdos699-palomar` / `PALOMAR-2026-12-14-000063`), power-of-two factor bounds (`arshad3e/erdos-699-index-3`), and computational sweeps (see **Prior work** below). No earlier public Lean 4 formalization settling this $i = 3$ central band ($10000\,(n - 2j)^6 \le n^5$), the rational cubic family (`familyAll` / `family` / `familyThree`), and the exact upstream bridge reductions (`exact_reduction`, `variant_reduction`) was found on 20 December 2026 in the sources checked. Of the $i = 3$ theorems proved here, `offFour` ($4 \nmid n$) is implied by the published Lean theorems of Jongsma (14 December 2026); `centerAll` and the cubic family are not covered in full by the statements of Jongsma, Lee and Shaik that we read (table under **Prior work**).

## The problem

[Erdős Problem #699](https://www.erdosproblems.com/699) (Erdős–Szekeres 1978; Guy, *Unsolved Problems in Number Theory*, B31) asks:

> For every $n, i, j \in \mathbb{N}$ with $1 \le i < j \le \lfloor n/2 \rfloor$, does there always exist a prime $p \ge i$ dividing $\gcd\bigl(\binom{n}{i}, \binom{n}{j}\bigr)$?

In [`FormalConjectures/ErdosProblems/699.lean`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjectures/ErdosProblems/699.lean), the open conjecture and its solved $j^2 < n$ variant are stated as:

```lean
-- @[category research open, question, AMS 11]
theorem erdos_699 :
    ∀ n i j : ℕ,
      1 ≤ i →
      i < j →
      j ≤ n / 2 →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j)

-- @[category research solved, AMS 11]
theorem erdos_699.variants.of_sq_lt :
    ∀ n i j : ℕ,
      1 ≤ i →
      i < j →
      j ≤ n / 2 →
      j ^ 2 < n →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j)
```

`Pinned.lean` binds these two propositions verbatim as `Farm699.Original` and `Farm699.Large`. Neither `Original` nor `Large` is claimed as a standalone proved theorem here: `Original` remains open, while `Large` (`erdos_699.variants.of_sq_lt`) is already known from Erdős–Szekeres (1978) and formalized in `PALOMAR-2026-10-27-000020`.

## What is Lean 4 kernel-verified

All 8 local modules (`Pinned`, `Witnesses`, `Family699`, `Center699`, `Bridge`, `Uniform`, `I3Families`, `Solution`) compile cleanly under Lean `v4.37.0` / Mathlib `v4.37.0`, pass `leanchecker` kernel replay, and pass out-of-band axiom auditing with zero `sorry`, zero `admit`, zero `native_decide` in `Solution.lean` and everything it imports (the 24 `sorry` of `Challenge.lean` are the deliberate statement holes), and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Summary of proved theorems

The eleven theorems of version 0.2.0 follow; the thirteen theorems of version 0.3.0 are summarised in the two tables of the section **Version 0.3.0** above.

| Theorem | Module | Statement summary |
|---|---|---|
| `Farm699.family` | `Family699` | For $x \ge 2$, $8n + 9(3x+1) = (3x+1)^3 + 16$, $24j = (3x+1)(3x)(3x+6)$, $\exists p \ge 3$ prime dividing $\gcd\bigl(\binom{n}{3}, \binom{n}{j}\bigr)$. |
| `Farm699.familyThree` | `Family699` | For $n \ge 3$, $j \ge 3$, $8(n-2) = (3x+3)(3x)(3x+6)$, $24j = (3x+3)(3x+2)(3x+8)$, $3 \mid \gcd\bigl(\binom{n}{3}, \binom{n}{j}\bigr)$. |
| `Farm699.familyAll` | `Family699` | For $t \ge 7$, $3 < j \le \lfloor n/2 \rfloor$, $8n + 9t = t^3 + 16$, $24j = t(t-1)(t+5)$, $\exists p \ge 3$ prime dividing $\gcd\bigl(\binom{n}{3}, \binom{n}{j}\bigr)$. |
| `Farm699.center` | `Center699` | For $n \ge 1{,}000{,}002$, $3 < j \le \lfloor n/2 \rfloor$, $4 \mid n$, $10000\,(n - 2j)^6 \le n^5$, $\exists p \ge 3$ prime dividing $\gcd\bigl(\binom{n}{3}, \binom{n}{j}\bigr)$. |
| `Farm699.offFour` | `Center699` | For $n \ge 30$, $3 < j \le \lfloor n/2 \rfloor$, $4 \nmid n$, $\exists p \ge 3$ prime dividing $\gcd\bigl(\binom{n}{3}, \binom{n}{j}\bigr)$. |
| `Farm699.centerAll` | `Center699` | Unconditional $i = 3$ central band: removes the $4 \mid n$ hypothesis from `center` using `offFour`. |
| `Farm699.split` | `Witnesses` | Combines `Region (n ≤ j^2)` and `Region (j^2 < n)` into `Original`. |
| `Farm699.goal_bridge` | `Bridge` | `Goal n i j ↔ Common n i j` (conjunction of divisibilities iff divisibility of `Nat.gcd`). |
| `Farm699.covered_case` | `Bridge` | For all $3 < j \le \lfloor n/2 \rfloor$ with `Covered n j`, `Common n 3 j` holds. |
| `Farm699.exact_reduction` | `Bridge` | `Original ↔ Large ∧ Remainder` (isolating remaining $n \le j^2$ uncovered cases). |
| `Farm699.variant_reduction` | `Bridge` | `Large ↔ HighRemainder` (removing covered $i = 3$ cases from the $j^2 < n$ region). |

In Lean 4 these are the public names, declared in `Solution.lean` over the backing theorems `family_thm`, `familyThree_thm`, `familyAll_thm` (`Family699.lean`), `center_thm`, `offFour_thm`, `centerAll_thm` (`Center699.lean`), `split_thm` (`Witnesses.lean`) and `goal_bridge_thm`, `covered_case_thm`, `exact_reduction_thm`, `variant_reduction_thm` (`Bridge.lean`); `Challenge.lean` states the same eleven theorems over Mathlib only, against word-for-word copies of the definitions `Original`, `Large`, `Goal`, `Region`, `Covered`, `Common`, `Remainder` and `HighRemainder`. The thirteen auxiliary lemmas of `Center699.lean` and `Family699.lean` (`closeCenter`, `extract`, `eq3`, `eq2`, `getThree`, `getTwo`, `forInt`, `getOne`, `tiny`, `powers`, `noPower`, `transfer`, `three`) are public declarations since the module-system port (a public theorem cannot use a private one inside `@[expose] public section`); their statements and proofs are unchanged.

### Proof overview

- **Off-four rows (`Center699.lean`, `Farm699.offFour`):** If no odd prime divides $\gcd\bigl(\binom{n}{3}, \binom{n}{j}\bigr)$, then every odd factor $m \mid 3\binom{n}{3}$ with $m \mid L\binom{n}{j}$ must divide $3L$ (`extract`). For $n = 2m$ with $m$ odd ($4 \nmid n$), applying this to $m$ and $n - 1$ forces $6j = cn$ with $1 \le c \le 3$ and an integer $x$ satisfying $(n - 1)x = 3c(6 - c) \in (0, 27]$, impossible for $n \ge 30$. For odd $n$, applying `extract` to $n$ and $n - 2$ forces $(n - 2)x = 8$, impossible for $n \ge 30$.
- **Central band at $i = 3$ (`Center699.lean`, `Farm699.center`, `Farm699.centerAll`):** For $4 \mid n$ and $S = n - 2 = 2t$ ($t$ odd), applying `extract` to $n - 1$ and $(n - 1)t$ at both $j$ and $n - j$ produces integers $l, a, b$, from which $X = 3(n + 1 - 4j) + 4l$, $Y = 2(b - a) - 9(n - 2j)$, $Z = 3dY - X(X - 9)$, and $W = 3Y^2 - (X - 12)Z$ (with $d = n - 2j$) satisfy the exact algebraic identity
  $$S^2 W = (X - 9)^2(X + 3) + 36\,S(X - 9),$$
  with $X \ne 9$ by congruence modulo $4$, $Z > -36$, and hence $W \ne 0$. The band hypothesis $10000\,d^6 \le n^5$ gives $10 X^3 \le S^2$ and $72 X \le S$, ruling out both $W \le -1$ and $W \ge 1$ for $n \ge 1{,}000{,}002$. Combining with `offFour` yields `centerAll` without any congruence assumption on $n$.
- **Rational cubic family (`Family699.lean`, `Farm699.family`, `Farm699.familyThree`, `Farm699.familyAll`):** Along the cubic $8n + 9t = t^3 + 16$, $24j = t(t-1)(t+5)$ ($t \ge 7$):
  - $t \equiv 2 \pmod 3$ has no solution because $t(t-1)(t+5)$ is not divisible by $3$;
  - $t = 3x + 3$ (`familyThree`) satisfies an explicit cofactor identity $1728\,n(n-1)\binom{j}{3} = \binom{n}{3} F$ with $3 \nmid F$, forcing $3 \mid \gcd\bigl(\binom{n}{3}, \binom{n}{j}\bigr)$;
  - $t = 3x + 1$ (`family`) has $n \equiv 1 \pmod 9$ and $(3x)^3 < 8n < (3x + 1)^3$, which rules out $n = 2^h$ (since $2^h \equiv 1 \pmod 9 \implies 6 \mid h$, making $8n$ a perfect cube); any odd prime $p \mid n$ satisfies $p \ne 3$ and $p \nmid j$ via the polynomial identity $(t^2 + 7t + 8)n = 3(t^2 + 3t - 8)j + 16$, hence $p \mid \gcd\bigl(\binom{n}{3}, \binom{n}{j}\bigr)$.
- **Exact upstream bridge (`Bridge.lean`, `Witnesses.lean`, `Pinned.lean`):** `Covered n j` collects the five covered $i = 3$ clauses (note that under $3 < j \le \lfloor n/2 \rfloor$, all $\mathbb{N}$-subtractions in `Covered` are strictly non-truncating), `covered_case` closes every covered $(n, 3, j)$, and `exact_reduction` / `variant_reduction` establish exact equivalences against the verbatim upstream propositions `Original` and `Large`.

### Non-vacuity witnesses

Every family is inhabited by infinitely many admissible pairs (with $3 < j \le \lfloor n/2 \rfloor$):

- `offFour`: $(n, j) = (30, 4)$ ($4 \nmid 30$, $3 < 4 \le 15$).
- `center` / `centerAll`: $(n, j) = (1{,}000{,}004, 500{,}002)$ and $(1{,}000{,}004, 500{,}001)$ ($4 \mid n$), and $(1{,}000{,}002, 500{,}001)$ ($4 \nmid n$).
- `family` ($t = 3x + 1$): $x = 2 \implies (n, j) = (37, 21)$ (smallest `family` witness, prime $p = 37$); $x = 4 \implies (n, j) = (262, 117)$ ($3 < 117 \le 131$); $x = 5 \implies (n, j) = (496, 210)$ ($4 \mid 496$).
- `familyThree` ($t = 3x + 3$): $x = 2 \implies (n, j) = (83, 42)$ (smallest `familyThree` witness); $x = 4 \implies (n, j) = (407, 175)$ (smallest with $3 < j \le \lfloor n/2 \rfloor$).
- `familyAll`: smallest witness with $3 < j \le \lfloor n/2 \rfloor$ is $t = 13$, giving $(n, j) = (262, 117)$.

## Prior work

Literature and public repository check performed on **20 December 2026**, with the $i = 3$ sources reread on **21 December 2026** (listed neutrally; no correctness claims are made about third-party preprints or repositories):

- **P. Erdős and G. Szekeres (1978),** *Some number theoretic problems on binomial coefficients*, Austral. Math. Soc. Gaz. **5**, 97–99 (and R. K. Guy, *Unsolved Problems in Number Theory*, Problem B31). Poses Problem #699, proves the inequality $\gcd\bigl(\binom{n}{i}, \binom{n}{j}\bigr) \ge \binom{n}{i}/\binom{j}{i} \ge (n/j)^i$ (giving the $j^2 < n$ regime), and poses the strict $p > i$ strengthening.
- **`google-deepmind/formal-conjectures`** ([`FormalConjectures/ErdosProblems/699.lean`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjectures/ErdosProblems/699.lean)). Formalizes `sylvester_schur` (solved), `erdos_699` (open), `erdos_699.variants.of_sq_lt` (solved, linked to `PALOMAR-2026-10-27-000020`), and `erdos_szekeres_strengthening` (open). We extract `Original` and `Large` verbatim in `Pinned.lean`.
- **`Paulee314/erdos699-lean` & `Paulee314/erdos699`** (P. Lee, Oct–Dec 2026; [`PALOMAR-2026-10-27-000020`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-27-000020&version=1), [Zenodo 25306667](https://zenodo.org/records/25306667) (16 Dec 2026, search below $2.2 \times 10^{12}$), [Zenodo 25396614](https://zenodo.org/records/25396614) (18 Dec 2026)). Lean 4 formalization of `erdos_699.variants.of_sq_lt` ($j^2 < n$), an $i = 3$ bound (`Erdos699I3.i3_bound`: if $3 < j$, $2j \le n$ and only the prime $2$ divides $\gcd\bigl(\binom{n}{3}, \binom{n}{j}\bigr)$, then $(n-2)(n-1)^2 < 18\,j^2(j-1)^2$, i.e. $n < 2 + 2.621\,j^{4/3}$), an $i \ge 4$ reduction, and exhaustive computational searches.
- **`dionyziuz/erdos699-palomar`** (E. Jongsma, Dec 2026; [`PALOMAR-2026-12-14-000063`](https://data.palomar-registry.org/entries/PALOMAR-2026-12-14-000063-v1.json)). Lean 4 + Mathlib formalization of 15 partial theorems, including $1 \le i \le 2$, $2j \le n \le 2j + 1$, near-central $(n - 2j + i)^{36} < n - i + 1$ and Farey neighborhoods for $i \ge 24$, sub-power and PNT regimes, and $i = 3$ eliminations including $32 \nmid n$ for $2j + 2 \le n$ (which implies $4 \nmid n$ on $2j + 2 \le n$; our `offFour` is a separate, self-contained Lean 4 proof of $4 \nmid n$ for all $3 < j \le \lfloor n/2 \rfloor$, $n \ge 30$, and is implied by that theorem together with the boundary theorem for $2j \le n \le 2j + 1$; our `centerAll` gives an $n^{5/6}$ central band specifically at $i = 3$, where the near-central theorem of that repository needs $i \ge 24$).
- **`Beltran12138/erdos-699-i3`** (Nov 2026) and **`manebimus/erdos-699-i3`** (Dec 2026). Study $i = 3$ counterexamples, noting $4 \mid n$ and power-of-two factor constraints (with partial Lean local lemmas in `Beltran12138` and computational searches).
- **`arshad3e/erdos-699-index-3`** (A. Shaik, Dec 2026; [Zenodo 25439464](https://zenodo.org/records/25439464) (v1.0.1, 20 Dec 2026), [Zenodo 25472381](https://zenodo.org/records/25472381) (v1.1.0, 21 Dec 2026), `formal-conjectures` issue `#10903`). Lean 4 formalization of `Erdos699.gcd_bound` ($16\,(N-1)^3 \le 27\,\gcd\bigl(\binom{N}{3}, \binom{N}{j}\bigr)^4$ for $4 \le j \le N/2$) and `erdos_699_three_shape` (a counterexample has $2^e$ dividing $n$, $n-1$, or $n-2$ with $16\,(n-1)^3 \le 27\cdot 2^{4e}$, i.e. $2^e \gtrsim 0.877\,(n-1)^{3/4}$), with a computer check of all rows of that shape: no $i = 3$ counterexample for $n \le 10^{24}$ (the repository README of 20 December 2026 reports $3.3 \times 10^{24}$).
- **`kingsgold/erdos-699-binomial-gcd`** (Z. Li, Dec 2026; [Zenodo 25365175](https://zenodo.org/records/25365175)). Exhaustive search to $2 \times 10^{10}$, strict-variant witnesses, and standalone Lean 4 packages.
- **`kingsgold/erdos699-formal-verification`** (A. Lee, 20 Dec 2026; [Zenodo 25454798](https://zenodo.org/records/25454798); found in the search of 21 December 2026). Reports an exhaustive verification of the full conjecture for all $1 \le i < j \le n/2$ up to $n = 10^{11}$, a targeted verification at $i = 3$ up to $n = 10^{21}$, and an unconditional bound $j \ge 166{,}471{,}660$ for any counterexample (any $i$), with a Lean 4 formalization without Mathlib. A restriction on counterexamples for general $i$, of the same kind as Lee's `i3_bound`; it neither implies nor is implied by the $i = 3$ theorems proved here. Not checked by us.
- **N. T. Nguyen** (21 Dec 2026; [Zenodo 25486730](https://zenodo.org/records/25486730)). A conditional finiteness result for $i = 3$ under a uniform $abc$ conjecture for number fields of degree at most $2$, with a Lean 4 certificate of polynomial identities; conditional, and different in kind from the unconditional families here. Not checked by us.
- **`zpx320/erdos-699`** (Dec 2026) and **`plasma-ai/erdos`** (Sep–Oct 2026). Index-3 cubic analyses, computational searches, and rational-$abc$ finiteness manuscripts.
- **Additional 2026 notes and submissions:** L. Price ($j \le 3i/2$ and $n = 2j$) and van Doorn–Rocca (index reductions) recorded on [`erdosproblems.com/699`](https://www.erdosproblems.com/699); reader submissions [`6nyjh5`](https://erdosproblemaday.com/submission/6nyjh5) (A. Menauges) and [`exam9v`](https://erdosproblemaday.com/submission/exam9v) (J. Agustin) on `erdosproblemaday.com`; `dcanter64/erdos-699`, `AIignment/erdos-699-general-proof`, `zaidwhy/erdos-swing`, `conglu1997/erdos_699_rust`; OEIS [`A399402`](https://oeis.org/A399402) (strict $p > i$ exceptions).

### The $i = 3$ results of Jongsma, Lee and Shaik compared with this repository

Statements below are copied from the sources (their Lean files and READMEs, read on 21 December 2026); we did not check the proofs.

| Source | Index-$3$ statements in its own terms | Relation to the theorems proved here |
|---|---|---|
| Jongsma, `dionyziuz/erdos699-palomar` (Lean 4, 14 Dec 2026) | `erdos699_i3_not_dvd_32`: for $3 < j$, $2j + 2 \le n$ and $32 \nmid n$, a prime $p \ge 3$ divides $\gcd\bigl(\binom{n}{3}, \binom{n}{j}\bigr)$; the same for ($32 \mid n$, $64 \nmid n$, $3 \nmid n$) and for ($64 \mid n$, $128 \nmid n$, $3 \nmid n$); a Diophantine reduction when $32 \mid n$ and $3 \mid n$; `erdos699_boundary_complete`: $2j \le n \le 2j + 1$ for all $1 \le i < j$; near-central band $(n - 2j + i)^{36} < n - i + 1$ for $i \ge 24$ only | `Farm699.offFour` ($n \ge 30$, $4 \nmid n$, all $3 < j \le \lfloor n/2 \rfloor$) is **implied**: $4 \nmid n$ gives $32 \nmid n$ when $2j + 2 \le n$, and $n \in \{2j, 2j + 1\}$ is the boundary theorem. It is a separate proof, not a new case. `Farm699.centerAll` ($i = 3$, $10000\,(n - 2j)^6 \le n^5$, $n \ge 1{,}000{,}002$) is **not covered**: it needs no hypothesis on $n$, whereas the theorems above leave open the rows with $32 \mid n$ and $128 \mid n$ or $3 \mid n$, and the near-central band of that repository is for $i \ge 24$. |
| Lee, `Paulee314/erdos699-lean` (Lean 4, 18 Dec 2026) | `Erdos699I3.i3_bound`: if $3 < j$, $2j \le n$ and every prime dividing $\gcd\bigl(\binom{n}{3}, \binom{n}{j}\bigr)$ is $2$, then $(n - 2)(n - 1)^2 < 18\,j^2(j - 1)^2$ (so $n < 2 + 2.621\,j^{4/3}$); `of_sq_lt` ($j^2 < n$); search: no counterexample below $2.2 \times 10^{12}$ | A restriction on $n$ in terms of $j$ for a hypothetical counterexample. It does not exclude any pair with $j$ close to $n/2$, so it neither implies nor is implied by `offFour`, `centerAll` or `familyAll`. |
| Shaik, `arshad3e/erdos-699-index-3` (Lean 4 + computation, 20--21 Dec 2026) | `erdos_699_three_shape`: a counterexample with $4 \le j \le n/2$ has $2^e \mid n$, $n - 1$ or $n - 2$ with $16\,(n-1)^3 \le 27\cdot 2^{4e}$; `gcd_bound`: $16\,(N-1)^3 \le 27\,\gcd\bigl(\binom{N}{3}, \binom{N}{j}\bigr)^4$; all rows of that shape checked up to $10^{24}$: no counterexample | A restriction on $n$ alone, complementary to the restrictions on $j$ proved here. As reported, the check subsumes every $(n, j)$ with $n \le 10^{24}$, hence the three families of this repository in that range; beyond it neither the shape theorem nor `gcd_bound` implies `centerAll` or `familyAll`, or conversely. |

An informal observation (not formalized here): for $n \ge 10$ the inequality $16\,(n-1)^3 \le 27\cdot 2^{4e}$ forces $e \ge 3$, so under Shaik's shape hypothesis a counterexample whose power of $2$ divides $n - 1$ or $n - 2$ has $n$ odd or $n \equiv 2 \pmod 8$, hence $32 \nmid n$, and Jongsma's first theorem applies to it. By these statements what remains open at $i = 3$ are rows with a large power of $2$ dividing $n$ itself; `centerAll` and `familyAll` apply to those rows without any hypothesis on $n$.

## How to verify

Requires [elan](https://github.com/leanprover/elan) (toolchain pinned in `lean-toolchain`: `leanprover/lean4:v4.37.0`, Mathlib `v4.37.0` = `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`) and Python 3:

```sh
./verify.sh
```

`verify.sh` fetches the prebuilt Mathlib cache when `.lake/packages/mathlib/.lake/build` is not already present, exports `LEAN_NUM_THREADS=1`, and runs:

1. `python3 -I -B scripts/check_statements.py` — a Python check that `Challenge.lean` copies the two pinned propositions and the seven project definitions (nine definitions in total) word for word from `Pinned.lean`, `Witnesses.lean`, `Bridge.lean` and `I3Families.lean`, and that the 24 statements are identical in `Challenge.lean`, `Solution.lean` and the backing `*_thm` theorems of the project files (with four negative controls).
2. `lake env lean Challenge.lean` — must elaborate with exactly 24 `declaration uses 'sorry'` warnings and no other diagnostic.
3. `lake build Pinned Witnesses Family699 Center699 Bridge Uniform I3Families` and `lake build Solution`.
4. `python3 scripts/lean_gate.py`, which performs:
   1. Heuristic source scan across all 8 local `.lean` files (`Pinned.lean`, `Witnesses.lean`, `Family699.lean`, `Center699.lean`, `Bridge.lean`, `Uniform.lean`, `I3Families.lean`, `Solution.lean`) and `lakefile.toml` (checking for `sorry`, `admit`, `native_decide`, `axiom`, metaprogramming, and disallowed compiler options).
   2. `lake build Pinned Witnesses Family699 Center699 Bridge Uniform I3Families Solution`.
   3. `lake-manifest.json` pinned-revision verification.
   4. Kernel replay of all 8 local modules via `leanchecker`.
   5. Out-of-band axiom audit via `scripts/lean/GateAudit.lean` (loading built `.olean` files as data) on all 48 audited declarations (the 24 public theorems named in `comparator.json` and their 24 backing `*_thm` theorems), confirming only `propext`, `Classical.choice`, and `Quot.sound`.

GitHub Actions CI (`.github/workflows/verify.yml`) runs `bash verify.sh` on every push, tag, and pull request. `verify.sh` and `scripts/lean_gate.py` live inside this repository; an independent verifier can run its own copy of the audit scripts against the Lean sources.

For registry comparison, `comparator.json` names the 24 public theorems, `Challenge.lean` is the Mathlib-only statement module and `Solution.lean` the solution module (`lake comparator --config comparator.json`); `.github/workflows/palomar-preflight.yml` runs Palomar's mechanical preflight on every push to `main`.

## Changes in 0.3.1

- Metadata and documentation update following Palomar Registry editorial review of `v0.3.0` (`97kh45mbn487`; mechanical verification passed with zero Lean proof errors). Every `.lean` file, `comparator.json`, `lake-manifest.json`, `lean-toolchain`, `verify.sh`, and `scripts/` file is **byte-identical** to `v0.3.0` (`47a4802a`).
- Documented Lean's `Nat.choose n k = 0` (`k > n`) zero convention and the intended in-range Erdős #699 application hypotheses for `Farm699.radical_family` (`0 < n`, `1 ≤ i < j ≤ n/2` with `j < m`; noting the zero-row case such as `n = 0, i = 1, j = 2, m = 3`) and `Farm699.lucas_witness` (`1 ≤ i < j ≤ n/2`, in particular `j ≤ n`; noting out-of-range `j > n` cases such as `n = 5, i = 2, j = 6, p = 5, k = 0`) across `README.md` and `formalization.yaml`.
- Clarified in the opening and abstracts that the seven version-0.2.0 index-3 results include `Farm699.offFour` as a separate proof of a previously covered case implied by Jongsma's `PALOMAR-2026-12-14-000063`; distinguished full-row vs. pair-level criteria in `README.md` (with the `n = 10, i = 3` contrast between `j = 4` and `j = 5`); named `Farm699.covered_more`'s exact two additions (`off_sixteen` and `prime_power_row`) separately from `Farm699.odd_part_row` (noting `n = 22, j = 4`); and updated `formalization.yaml` source relationships to `adapts` for Erdős–Szekeres (1978) (`Farm699.shape_dvd` and divisibility-comparison criteria) and Lucas (1878) (`Farm699.lucas_witness` via Mathlib).

## Changes in 0.3.0

- Added `Uniform.lean` (eight uniform families for every index) and `I3Families.lean` (three-power rows, prime-power rows, odd-part rows, off-sixteen rows and `covered_more` at index 3), with thirteen new statements in `Challenge.lean` and `Solution.lean`, the definition `CoveredMore` copied into `Challenge.lean`, and the thirteen names added to `comparator.json` and `scripts/check_statements.py`.
- `verify.sh` expects `24` statement holes, builds the two new modules and audits the 24 public and 24 backing theorems; `lakefile.toml` lists the two new libraries and carries version `0.3.0`.
- No earlier Lean file or theorem was changed: `Pinned.lean`, `Witnesses.lean`, `Family699.lean`, `Center699.lean` and `Bridge.lean` are byte-identical to version 0.2.0, and the eleven earlier statements in `Challenge.lean` and `Solution.lean` are unchanged.
- Before publication, an independent proof-blind statement check found that the first statement of `radical_family` combined `m ∣ n` with `m > n/2`, which forces `m = n` and made it a duplicate of `squarefree_family`. It now assumes `j < m` instead, covers proper squarefree divisors (for example `n = 12`, `m = 6`, `i = 1`, `2 ≤ j ≤ 5`), and `squarefree_family` is its instance `m = n`; all mechanical checks were re-run on the corrected statement. The same check asked for the upstream commit named in `Challenge.lean` to match `Pinned.lean`, for the hypothesis of `lucas_witness` to be quoted as `n % p = k`, and for the headers of `Challenge.lean` and `Solution.lean` to name `I3Families.lean`; all three were made. Independent cross-family v2 rechecks then passed both the proof-blind statement check (`MATCH / NON-VACUOUS (24/24)`) and the blind adversarial review (`NO OBJECTION FOUND`).

## Changes in 0.2.0

- Ported the project from Lean and Mathlib `v4.34.1` to `v4.37.0` (Palomar's supported toolchain floor is `v4.35.0-rc2`) and to Lean's module system: every Lean file starts with `module`, every import is public, and every file exports its declarations with `@[expose] public section`; `scripts/lean/GateAudit.lean` makes `main` public for `lean --run`. A normalized diff of every Mathlib and core name the proofs use between the two toolchains showed one change of statement: `Nat.strong_induction_on` renamed its induction-hypothesis binder, so the case tag of the `induction ... using` in `powers` became `ind`; that is the only proof-line edit. The thirteen auxiliary lemmas lost `private` (see above). The statements of the eleven headline theorems and all other proof lines are unchanged.
- Added `Challenge.lean` (Mathlib-only: the two pinned propositions, the six project definitions the statements reach, and the eleven headline statements with `sorry`), `Solution.lean` (proves them from the project files), `comparator.json`, a root `formalization.yaml` (replacing the `palomar/` draft) and the Palomar preflight workflow.
- The eleven headline theorems keep their public names, now declared in `Solution.lean`; their proofs are `family_thm`, `familyThree_thm`, `familyAll_thm` (`Family699.lean`), `center_thm`, `offFour_thm`, `centerAll_thm` (`Center699.lean`), `split_thm` (`Witnesses.lean`) and `goal_bridge_thm`, `covered_case_thm`, `exact_reduction_thm`, `variant_reduction_thm` (`Bridge.lean`), with the same statements as before.
- `verify.sh` additionally checks the definition and statement identity between `Challenge.lean`, `Solution.lean` and the project files, elaborates `Challenge.lean` (exactly eleven `sorry` warnings), and runs the gate on `Solution` as well (22 audited declarations).
- Corrected the author metadata to Nicolas Fernando Martini (the 0.1.0 files carried a wrong name).

## AI involvement

- **Proof discovery and Lean 4 formalization:** Codex (`gpt-6.3-astra`).
- **Port to Lean/Mathlib v4.37.0 and the module system, `Challenge.lean`/`Solution.lean`, registry metadata and preflight workflow:** GLM 5.4 (version 0.2.0); checked by the same mechanical gate, the textual identity check in `verify.sh` and `lake comparator`, with no separate agent statement check of these additions.
- **Uniform families and new index-3 rows (`Uniform.lean`, `I3Families.lean`, version 0.3.0):** GLM 5.4; checked by the same mechanical gate, the textual identity check in `verify.sh`, `lake comparator`, second-kernel dry runs (`con-ron`, `nanoda_bin`) and an exact small-case verifier with 24 planted failure controls.
- **Independent cross-family v0.3.0 statement check and blind adversarial review (24 December 2026):** Gemini sessions independent of the GLM 5.4 author. Round 1 flagged the `m > n/2` degeneracy in the draft `Farm699.radical_family` statement and metadata provenance; after revising `radical_family` to `j < m` and switching `formalization.yaml` to pure source-based provenance, independent Gemini v2 rechecks passed both the proof-blind statement check (`MATCH / NON-VACUOUS (24/24)`) and the blind adversarial review (`NO OBJECTION FOUND`, including standalone verifier re-execution and exact `stdout_sha256` reproduction); scrubbed review summaries are archived under `docs/reviews/`.
- **Independent blind mathematical review:** cross-family AI referee review (no objection found).
- **Independent blind Lean statement audit:** cross-family AI statement check against upstream `FormalConjectures/ErdosProblems/699.lean` (pass, zero critical or major issues).
- **Human review and publication:** Nicolas Fernando Martini reviewed the result, prior-work record, and release packaging and authorized publication.

## Citation

See [`CITATION.cff`](CITATION.cff).

## License

Original code and Lean 4 proofs in this repository are licensed under the [Apache License, Version 2.0](LICENSE) (`Copyright 2026 Nicolas Fernando Martini`).  
`Pinned.lean` contains verbatim proposition statements from `google-deepmind/formal-conjectures` licensed under the Apache License, Version 2.0; see [`NOTICE`](NOTICE) for full attribution.

Contact: open an issue in this repository.
