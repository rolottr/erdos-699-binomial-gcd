#!/usr/bin/env python3
"""Check that Challenge.lean copies the definitions word for word and states what Solution.lean proves.

Text comparison (whitespace-normalised), run by verify.sh. Nothing here is a Lean check: the kernel
checks are `lake build`, `leanchecker` and the out-of-band axiom audit of scripts/lean_gate.py, and the
statement match between Challenge.lean and Solution.lean that a registry makes is `lake comparator`.
Twenty-three negative controls at the end show that the comparison fails on a changed statement, a missing
statement, a changed definition and a Solution that differs from the Challenge (including the version 0.4.0,
0.5.0, 0.6.0 and 0.7.0 statements).
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
# public name -> source file of its backing theorem NAME_thm
BACKING = {"family": "Family699.lean", "familyThree": "Family699.lean", "familyAll": "Family699.lean",
           "center": "Center699.lean", "offFour": "Center699.lean", "centerAll": "Center699.lean",
           "split": "Witnesses.lean", "goal_bridge": "Bridge.lean", "covered_case": "Bridge.lean",
           "exact_reduction": "Bridge.lean", "variant_reduction": "Bridge.lean",
           "shape_dvd": "Uniform.lean", "coprime_dvd_choose": "Uniform.lean",
           "large_divisor_family": "Uniform.lean", "strict_large_divisor": "Uniform.lean",
           "prime_power_family": "Uniform.lean", "lucas_witness": "Uniform.lean",
           "radical_family": "Uniform.lean", "squarefree_family": "Uniform.lean",
           "three_power_row": "I3Families.lean", "prime_power_row": "I3Families.lean",
           "odd_part_row": "I3Families.lean", "off_sixteen": "I3Families.lean",
           "covered_more": "I3Families.lean",
               "odd_part_gap_law": "GapLaws.lean", "even_gap_law": "GapLaws.lean",
               "half_gap_law": "GapLaws.lean", "half_prime_power_row": "GapLaws.lean",
               "three_prime_power_row": "GapLaws.lean", "covered_r4": "GapLaws.lean",
               "half_c_identity": "RowFamilies.lean", "odd_c_identity_plus": "RowFamilies.lean",
               "odd_c_identity_minus": "RowFamilies.lean",
               "half_odd_multiple_prime_power_row": "RowFamilies.lean",
               "odd_multiple_prime_power_row": "RowFamilies.lean", "covered_r5": "RowFamilies.lean",
                 "uniform_gap_law": "UniformGap.lean", "uniform_shift_gap_law": "UniformGap.lean",
                 "covered_uniform": "UniformGap.lean", "i4_gap_law_zero": "UniformGap.lean",
                 "i4_gap_law_one": "UniformGap.lean", "i4_gap_law_two": "UniformGap.lean",
                 "i4_gap_law_three": "UniformGap.lean", "covered_i4": "UniformGap.lean",
                 "i4_half_prime_power_row": "UniformGap.lean", "even_multiple_prime_power_row": "UniformGap.lean",
                 "i4_three_prime_power_row": "UniformGap.lean", "covered_r6": "UniformGap.lean",
                 "covered_i4_r6": "UniformGap.lean",
                 "lucas_witness_self": "RoughRows.lean", "large_divisor_successor_row": "RoughRows.lean",
                 "large_odd_divisor_row": "RoughRows.lean", "large_odd_divisor_row_of_bound": "RoughRows.lean",
                 "i5_half_prime_power_row": "RoughRows.lean", "i5_half_power_midpoint": "RoughRows.lean",
                 "covered_r7": "RoughRows.lean", "covered_i4_r7": "RoughRows.lean",
                 "covered_i5_r7": "RoughRows.lean"}
# definition -> source file
DEFINITIONS = {"Original": "Pinned.lean", "Large": "Pinned.lean", "Goal": "Witnesses.lean", "Region": "Witnesses.lean",
               "Covered": "Bridge.lean", "Common": "Bridge.lean", "Remainder": "Bridge.lean",
               "HighRemainder": "Bridge.lean", "CoveredMore": "I3Families.lean",
               "HalfPrimePowerRow": "GapLaws.lean", "ThreePrimePowerRow": "GapLaws.lean",
               "CoveredR4": "GapLaws.lean", "CoveredR5": "RowFamilies.lean",
                 "CoveredU": "UniformGap.lean", "CoveredI4": "UniformGap.lean",
                 "EvenMultiplePrimePowerRow": "UniformGap.lean", "CoveredR6": "UniformGap.lean",
                 "HalfPrimePowerRowI4": "UniformGap.lean", "ThreePrimePowerRowI4": "UniformGap.lean",
                 "CoveredI4R6": "UniformGap.lean",
                 "LargeDivisorSuccessorRow": "RoughRows.lean", "LargeOddDivisorRow": "RoughRows.lean",
                 "HalfPrimePowerRowI5": "RoughRows.lean", "CoveredR7": "RoughRows.lean",
                 "CoveredI4R7": "RoughRows.lean", "CoveredI5R7": "RoughRows.lean"}


def norm(s):
    return re.sub(r"\s+", " ", s).strip()


def strip_docs(text):
    text = re.sub(r"(?m)^\s*--.*$", "", text)            # line comments
    return re.sub(r"/--.*?-/\n", "", text, flags=re.S)   # docstrings


def decl(text, name):
    """A definition or structure, from its keyword to the next top-level line."""
    m = re.search(r"(?m)^(?:noncomputable\s+)?(?:def|structure)\s+" + re.escape(name) + r"(?![\w.])", text)
    assert m, f"definition {name} not found"
    lines = text[m.start():].split("\n")[1:]
    out = []
    for i, l in enumerate(lines):
        if l.startswith((" ", "\t")):
            out.append(l)
        elif not l.strip() and i + 1 < len(lines) and lines[i + 1].startswith((" ", "\t")):
            out.append(l)
        else:
            break
    return norm("\n".join([text[m.start():].split("\n")[0]] + out))


def prefix_before(text, decl_pattern):
    """The `open ... in` / `omit ... in` lines right before the declaration (a doc comment may sit between)."""
    m = re.search(r"(?m)" + decl_pattern, text)
    assert m, decl_pattern
    before = text[:m.start()].rstrip("\n").split("\n")
    if before and before[-1].lstrip().startswith("/--"):
        before = before[:-1]
    out = []
    while before and re.match(r"^(open|omit)\b.*\bin$", before[-1].strip()):
        out.insert(0, before[-1].strip())
        before = before[:-1]
    return out


def check(challenge_text, solution_text, root=ROOT):
    challenge = strip_docs(challenge_text)

    # 1. the two pinned upstream propositions and the twenty-six project definitions the statements reach:
    #    Challenge.lean == source file
    for name, source in DEFINITIONS.items():
        src = strip_docs((root / source).read_text(encoding="utf-8"))
        assert decl(src, name) == decl(challenge, name), \
            f"Challenge.lean: definition {name} differs from {source}"
    print(f"PASS: the {len(DEFINITIONS)} definitions are identical in Challenge.lean and the project files")

    # 2. the statements: Challenge.lean == Solution.lean == backing theorem, `open ... in` prefixes included
    c = {m.group(1): norm(m.group(2)) for m in
         re.finditer(r"(?m)^theorem (\w+) (.*?):= by\n  sorry$", challenge_text, re.S)}
    s = {m.group(1): norm(m.group(2)) for m in
         re.finditer(r"(?m)^theorem (\w+) (.*?) :=", solution_text, re.S)}
    expected = sorted(BACKING)
    assert sorted(c) == expected, f"Challenge.lean states {sorted(c)}"
    assert sorted(s) == expected, f"Solution.lean proves {sorted(s)}"
    for name in expected:
        src = (root / BACKING[name]).read_text(encoding="utf-8")
        m = re.search(r"(?m)^theorem " + name + r"_thm\b(.*?) :=", src, re.S)
        assert m, f"{BACKING[name]}: missing {name}_thm"
        assert c[name] == s[name] == norm(m.group(1)), (name, c[name], s[name], norm(m.group(1)))
        pc = prefix_before(challenge_text, r"^theorem " + name + r" ")
        ps = prefix_before(solution_text, r"^theorem " + name + r" ")
        pb = prefix_before(src, r"^theorem " + name + r"_thm")
        assert pc == ps == pb, (name, pc, ps, pb)
    print(f"PASS: the {len(expected)} statements are identical in Challenge.lean, Solution.lean and the project files")


def main():
    challenge_text = (ROOT / "Challenge.lean").read_text(encoding="utf-8")
    solution_text = (ROOT / "Solution.lean").read_text(encoding="utf-8")
    check(challenge_text, solution_text)
    if "--no-controls" in sys.argv:
        return
    # negative controls: each changed copy must be rejected
    controls = [
        ("a changed statement (goal_bridge: Common -> ¬ Common)", "challenge",
         lambda t: t.replace("↔ Common n i j := by", "↔ ¬ Common n i j := by", 1)),
        ("a missing statement (center dropped)", "challenge",
         lambda t: re.sub(r"(?m)^/--[^\n]*`center_thm`[^\n]*\ntheorem center .*?:= by\n  sorry\n\n", "", t, flags=re.S)),
        ("a changed definition (¬ 4 ∣ n -> ¬ 8 ∣ n in Covered)", "challenge",
         lambda t: t.replace("¬ 4 ∣ n) ∨", "¬ 8 ∣ n) ∨", 1)),
        ("Solution differing from Challenge (3 ≤ n -> 4 ≤ n in familyThree)", "solution",
         lambda t: t.replace("theorem familyThree (n j x : ℕ) (hn0 : 3 ≤ n)", "theorem familyThree (n j x : ℕ) (hn0 : 4 ≤ n)", 1)),
        ("a changed version 0.4.0 statement (covered_r4: Common -> ¬ Common)", "challenge",
         lambda t: t.replace("(hc : CoveredR4 n j) : Common n 3 j := by", "(hc : CoveredR4 n j) : ¬ Common n 3 j := by", 1)),
        ("a changed version 0.4.0 definition (8 ≤ n -> 9 ≤ n in CoveredR4)", "challenge",
         lambda t: t.replace("(8 ≤ n ∧ 2 ∣ n ∧ ¬ (n - 1) ∣", "(9 ≤ n ∧ 2 ∣ n ∧ ¬ (n - 1) ∣", 1)),
        ("a changed version 0.5.0 statement (48 * c ^ 2 -> 47 * c ^ 2 in half_odd_multiple_prime_power_row)", "challenge",
         lambda t: t.replace("(hx : 48 * c ^ 2 ≤ p ^ e)", "(hx : 47 * c ^ 2 ≤ p ^ e)", 1)),
        ("a changed version 0.5.0 statement (half_c_identity: - c ^ 2 -> + c ^ 2)", "challenge",
         lambda t: t.replace("4 * ((q - 2 * c * (t - 1)) ^ 2 - c ^ 2) := by", "4 * ((q - 2 * c * (t - 1)) ^ 2 + c ^ 2) := by", 1)),
        ("a changed version 0.5.0 definition (CoveredR5: 3 * (n - 2 * j) -> 3 * (n - 2 * j + 1))", "challenge",
          lambda t: t.replace("Odd u ∧ ¬ u ∣ 3 * (n - 2 * j)) ∨", "Odd u ∧ ¬ u ∣ 3 * (n - 2 * j + 1)) ∨", 1)),
        ("a changed version 0.6.0 statement (uniform_shift_gap_law: t + 1 -> t in the length)", "challenge",
          lambda t: t.replace("m ∣ j.descFactorial (t + 1) := by", "m ∣ j.descFactorial t := by", 1)),
        ("a changed version 0.6.0 definition (CoveredI4: j - 1 -> j + 1 in the second clause)", "challenge",
          lambda t: t.replace("¬ u ∣ j * (j - 1)) ∨", "¬ u ∣ j * (j + 1)) ∨", 1)),
        ("Solution differing from Challenge (5 ≤ p -> 7 ≤ p in i4_half_prime_power_row)", "solution",
         lambda t: t.replace("theorem i4_half_prime_power_row (n j p e t : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)",
                             "theorem i4_half_prime_power_row (n j p e t : ℕ) (hp : p.Prime) (hp5 : 7 ≤ p)", 1)),
        ("a changed version 0.6.0 statement (even_multiple_prime_power_row: 4 * C -> 3 * C)", "challenge",
         lambda t: t.replace("(hx : 4 * C ≤ p ^ e) (hn : n = C * p ^ e) (hj : 4 ≤ j)", "(hx : 3 * C ≤ p ^ e) (hn : n = C * p ^ e) (hj : 4 ≤ j)", 1)),
        ("a changed version 0.6.0 statement (i4_three_prime_power_row: 3 * p ^ e + t -> 2 * p ^ e + t)", "challenge",
         lambda t: t.replace("(ht : t < 4) (hn : n = 3 * p ^ e + t) (hj : 5 ≤ j)", "(ht : t < 4) (hn : n = 2 * p ^ e + t) (hj : 5 ≤ j)", 1)),
        ("a changed version 0.6.0 definition (CoveredR6: CoveredR5 -> CoveredR4)", "challenge",
         lambda t: t.replace("def CoveredR6 (n j : ℕ) : Prop := CoveredR5 n j ∨", "def CoveredR6 (n j : ℕ) : Prop := CoveredR4 n j ∨", 1)),
        ("a changed version 0.7.0 statement (lucas_witness_self: i ^ 2 -> i in the modulus)", "challenge",
         lambda t: t.replace("(hn : n % i ^ 2 < i) (hj : n % i < j % i)", "(hn : n % i < i) (hj : n % i < j % i)", 1)),
        ("Solution differing from Challenge (C ^ 2 + 4 ≤ 4 * v -> C ^ 2 + 4 < 4 * v in large_divisor_successor_row)", "solution",
         lambda t: t.replace("(hprv : ∀ q, q.Prime → q ∣ v → i < q) (hs : C ^ 2 + 4 ≤ 4 * v)",
                             "(hprv : ∀ q, q.Prime → q ∣ v → i < q) (hs : C ^ 2 + 4 < 4 * v)", 1)),
        ("a changed version 0.7.0 statement (large_odd_divisor_row: 3 ∣ C -> 2 ∣ C)", "challenge",
         lambda t: t.replace("(h3 : ¬ 3 ∣ u ∨ 3 ∣ C)\n    (hs : 3 * (C - 2) * (C ^ 2 - 4) < (n - 1) * (n / 2 - 1))",
                             "(h3 : ¬ 3 ∣ u ∨ 2 ∣ C)\n    (hs : 3 * (C - 2) * (C ^ 2 - 4) < (n - 1) * (n / 2 - 1))", 1)),
        ("a changed version 0.7.0 statement (large_odd_divisor_row_of_bound: 8 * C + 24 -> 4 * C + 24)", "challenge",
         lambda t: t.replace("(hb : 8 * C + 24 ≤ u ^ 2) (hj : 4 ≤ j)", "(hb : 4 * C + 24 ≤ u ^ 2) (hj : 4 ≤ j)", 1)),
        ("a changed version 0.7.0 statement (i5_half_prime_power_row: t < 2 -> t < 3)", "challenge",
         lambda t: t.replace("(ht : t < 2) (hn : n = 2 * p ^ e + t) (hj : 6 ≤ j)",
                             "(ht : t < 3) (hn : n = 2 * p ^ e + t) (hj : 6 ≤ j)", 1)),
        ("a changed version 0.7.0 statement (i5_half_power_midpoint: t < 4 -> t < 5)", "challenge",
         lambda t: t.replace("(ht : t < 4)\n    (hn : n = 2 * p ^ e + t) :", "(ht : t < 5)\n    (hn : n = 2 * p ^ e + t) :", 1)),
        ("a changed version 0.7.0 definition (CoveredR7: CoveredR6 -> CoveredR4)", "challenge",
         lambda t: t.replace("def CoveredR7 (n j : ℕ) : Prop := CoveredR6 n j ∨", "def CoveredR7 (n j : ℕ) : Prop := CoveredR4 n j ∨", 1)),
        ("a changed version 0.7.0 definition (HalfPrimePowerRowI5: t < 2 -> t < 4)", "challenge",
         lambda t: t.replace("p.Prime ∧ 0 < e ∧ t < 2 ∧ n = 2 * p ^ e + t", "p.Prime ∧ 0 < e ∧ t < 4 ∧ n = 2 * p ^ e + t", 1)),
    ]
    for label, which, mutate in controls:
        c2 = mutate(challenge_text) if which == "challenge" else challenge_text
        s2 = mutate(solution_text) if which == "solution" else solution_text
        assert (c2 != challenge_text) == (which == "challenge") and (s2 != solution_text) == (which == "solution"), \
            f"control did not change anything: {label}"
        try:
            check(c2, s2)
        except AssertionError:
            print(f"PASS: negative control rejected ({label})")
        else:
            raise AssertionError(f"negative control NOT rejected: {label}")


if __name__ == "__main__":
    main()
