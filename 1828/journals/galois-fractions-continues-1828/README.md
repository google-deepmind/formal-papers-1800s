# Démonstration d'un théorème sur les fractions continues périodiques

> This formalization is of the published version of the paper — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Évariste Galois, *Démonstration d'un théorème sur les fractions continues périodiques*, *Annales de Mathématiques pures et appliquées* 19 (1828–1829), 294–301 (*Œuvres mathématiques*, Gauthier-Villars, 1897, pp. 1–8; Public Domain).

## Source & Attribution

- **Source:** Évariste Galois, *Démonstration d'un théorème sur les fractions continues périodiques*, *Annales de Mathématiques pures et appliquées*, tome 19 (1828–1829), pp. 294–301 — <https://www.numdam.org/item/AMPA_1828-1829__19__294_0/>
- **License:** `LicenseRef-PublicDomain` (public domain worldwide; Lean 4 formalization licensed under Apache-2.0)

## Main Results

- `periodicCF_irrational`, `periodicCF_gcf_h`, `periodicCF_gcf_s_get?`, `periodicCF_convs_converge`: Irrationality of purely periodic continued fractions `periodicCF L`, exact agreement of the head and partial-quotient stream of Mathlib's `GenContFract.of (periodicCF L)` with the periodic repetition of `L`, and convergence of its convergents.
- `galois_theorem` (Théorème, `.source/main.tex:31–42`): If a root of a rational polynomial `P` of arbitrary degree is a purely periodic continued fraction `A = periodicCF L`, then `-1 / B` (where `B = periodicCF L.reverse`) is a distinct root of `P`.
- `galois_theorem_unit_interval` (`.source/main.tex:43–53`): Unit-interval case `0 < 1 / periodicCF L < 1`, yielding the distinct conjugate root `-periodicCF L.reverse`.
- `galois_theorem_neg_unit_interval` (`.source/main.tex:54–55`): Negative unit-interval case `-1 < -1 / periodicCF L < 0`, yielding the distinct conjugate root `periodicCF L.reverse > 1`.
- `galois_reduced_bounds` (`.source/main.tex:54–55`): Conjugate root bounds `1 < periodicCF L` and `-1 < -1 / periodicCF L.reverse < 0`.
- `galois_preperiod_elimination` (`.source/main.tex:56–62`): Galois's pre-period elimination argument for an eventually periodic continued fraction whose conjugate root lies in `(-1, 0)`.
- `galois_converse_reduced_quadratic` (`.source/main.tex:56–63`): Unconditional converse for any integer quadratic `a x² + b x + c = 0` (`a ≠ 0`) with an irrational root `x > 1` and conjugate root `-1 < x' < 0`.
- `symmetric_period_quadratic` (`.source/main.tex:64–65`): Characterization of palindromic periods `L.reverse = L` via `A x² - (A² - 1) x - A = 0` and symmetric integer quadratics `a x² - b x - a = 0`.
- `symmetric_quadratic_periodic_symmetric` (`.source/main.tex:66–68`): Converse for `a x² - b x - a = 0` (`a > 0`, `b > 0`), showing an irrational positive root has a purely periodic palindromic continued fraction.
- `galois_sub_inv_identity`, `galois_example_transformed`, `galois_example_roots` (`.source/main.tex:69–89`): Galois's worked example `3 x² - 16 x + 18 = 0` and transformed equation `3 y² - 2 y - 3 = 0` with `y = periodicCF [1, 2, 1] = (1 + √10) / 3` and roots `cfEval [3] y` and `3 - y = cfEval [1, 1, 1, 1] y`.

## Formalization Notes

- **Canonical continued-fraction bridge**: `periodicCF L` is defined via the positive root of the quadratic associated to the 2×2 matrix `cfMat L`, proved to be the unique positive fixed point of `cfEval L`, and bridged directly to Mathlib's `GenContFract.of` (`periodicCF_gcf_h`, `periodicCF_gcf_s_get?`, `periodicCF_convs_converge`).
- **Clarified hypotheses**: `IsValidPeriod L` makes explicit that a period is a nonempty list of positive integers (`≥ 1`). In `galois_converse_reduced_quadratic` and `symmetric_quadratic_periodic_symmetric`, `Irrational x` is made explicit (excluding reducible quadratics such as `2 x² - 3 x - 2 = 0` whose roots `2` and `-1/2` are rational with terminating continued fractions), and `0 < a`, `0 < b` in `symmetric_quadratic_periodic_symmetric` correspond to Galois's sign-change argument at `-1, 0, 1, +∞` (`.source/main.tex:68`).
- **Worked example notation**: In the 1897 transcription (`.source/main.tex:85`), the second root of `3 x² - 16 x + 18 = 0` is printed as `3 - 1/(1 + 1/(2 + ...))` rather than `3 - (1 + 1/(2 + ...)) = 3 - y`, whereas the subsequent expansion in `.source/main.tex:89` gives the true expansion `[1; 1, 1, 1, 1, 2, 1, ...]`; `galois_example_roots` formalizes the exact identity `cfEval [1, 1, 1, 1] y = 3 - y`.
- Formalized in Lean 4 (`v4.36.0`) under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero custom axioms.
