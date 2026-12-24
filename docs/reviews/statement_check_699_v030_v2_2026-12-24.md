<!-- Scrubbed public copy of the independent v2 proof-blind statement check; local staging paths removed. -->
# Proof-Blind Statement Check (v2 Delta): Erdős Problem #699 (v0.3.0)

- **Date:** 2026-12-24
- **Reviewer family:** Gemini (independent of the GLM 5.4 author)
- **Target:** `Challenge.lean`, `comparator.json`, `Pinned.lean` (v2 delta against v1 draft)
- **Proof-Blindness:** Strictly proof-blind; read only the statement, pinned upstream, and comparator files.
- **Verdict:** **`MATCH / NON-VACUOUS (24/24)`** — F1 (`Farm699.radical_family`) and all 4 minor docstring/SHA nits from the v1 review are cleanly resolved, with zero regressions across the other 23 theorems, `Pinned.lean`, and `comparator.json`.

---

## 1. Fix Verification: F1 (`Farm699.radical_family`)

v2 statement (`Challenge.lean:245-248`):

```lean
theorem radical_family (n i j m : ℕ) (hi : 1 ≤ i) (hij : i < j)
    (hm : Squarefree m) (hmn : m ∣ n) (hpr : ∀ q, Nat.Prime q → q ∣ m → i < q)
    (hjm : j < m) : ∃ p : ℕ, Nat.Prime p ∧ i < p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)
```

- **Degeneracy eliminated:** Replacing `(hj : j ≤ n / 2) ... (hsize : n / 2 < m)` with `(hjm : j < m)` removes the `m = n` collapse; `radical_family` is now genuinely more general than `squarefree_family` (which is explicitly documented in the table as the `m = n` specialization under `j ≤ n / 2`).
- **Soundness across edge cases (including dropped `j ≤ n / 2`):**
  - Since `1 ≤ i < j < m` and `Squarefree m`, `m ≥ 3` has at least one prime divisor `q`, and every prime `q ∣ m` satisfies `q > i`.
  - If `n = 0`: `0.choose i = 0.choose j = 0`, `gcd = 0`, so any prime `p ∣ m` satisfies `i < p` and `p ∣ 0`.
  - If `n > 0`: every prime `q ∣ m` divides `n` and exceeds `i`, hence divides `n.choose i`. If no prime `q ∣ m` divided `n.choose j`, then `j * n.choose j = n * (n - 1).choose (j - 1)` would force `q ∣ j` for all primes `q ∣ m`, giving `m ∣ j` by `Squarefree m` and contradicting `0 < j < m`.
- **Python verification (`0 ≤ n < 65`, `1 ≤ m < 65`):** 23,713 valid `(n, i, j, m)` tuples tested with **0 failures** (including 10,603 `n = 0` cases, 7,757 `j > n / 2` cases, 2,507 proper-divisor `m < n` cases with `n > 0`, and 461 non-squarefree `n` cases).
- **Concrete proper-divisor witnesses:**
  - `n = 12, m = 6, i = 1, 2 ≤ j ≤ 5`: `gcd(12, C(12, j))` equals `6, 4, 3, 12`, with prime witnesses `{2, 3}`, `{2}`, `{3}`, `{2, 3}` (all `> 1`).
  - `n = 140, m = 35, i = 4, j = 20` (non-squarefree `n`, higher `i`): `35 ∣ 140`, `Squarefree 35`, primes `{5, 7} > 4`, `4 < 20 < 35`, prime witnesses `{5, 7, 23, 137, 139}` (all `> 4`).

---

## 2. Verification of the 4 Minor Docstring / Metadata Nits

1. **Upstream SHA alignment (`Challenge.lean:15-17` vs `Pinned.lean:9`):** Both now cite commit `052e41081fc7cd924311c33dbde51b56b2d6dd40` (with `Challenge.lean` also noting byte-identity at `ecc6eb8fff91580c0a16ad135adae1d1323b2c35`). Resolved.
2. **`lucas_witness` docstring table (`Challenge.lean:193`):** Updated from `` `p ∣ n - k` `` to `` `p` prime, `n % p = k`, `k < i < p`, `k < j % p` ``, matching the Lean signature exactly. Resolved.
3. **Header definition provenance (`Challenge.lean:22`):** Now lists `Pinned.lean`, `Witnesses.lean`, `Bridge.lean`, and `I3Families.lean`. Resolved.
4. **v0.3.0 section summary prose (`Challenge.lean:180-184`):** Accurately distinguishes the 2 divisibility lemmas (`shape_dvd`, `coprime_dvd_choose`), 6 sufficient conditions (`> i`, or `≥ ℓ` for `large_divisor_family`), and 5 `i = 3` rows (`≥ 3`, or `3` for `three_power_row`), while explicitly stating that `Original` remains open (11 v0.2.0 + 13 v0.3.0 = 24 theorems). Resolved.

---

## 3. Zero-Regression Check

- Diffing the v2 statement bundle against v1 confirms:
  - `Pinned.lean`: **byte-identical** to v1 (matches upstream `Erdos699.erdos_699` and `erdos_699.variants.of_sq_lt` character-for-character).
  - `comparator.json`: **byte-identical** to v1 (exact ordered 24/24 theorem bijection with `Challenge.lean`; `permitted_axioms` strictly `["propext", "Quot.sound", "Classical.choice"]`).
  - `Challenge.lean`: all 9 definitions and all other 23 theorem signatures are **byte-identical** to v1; zero `axiom`/`opaque`/`constant`/`unsafe`/`partial` declarations.

**Final Verdict:** `MATCH / NON-VACUOUS (24/24)`
