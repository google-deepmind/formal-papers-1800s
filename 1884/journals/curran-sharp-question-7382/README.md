# Question 7382 and its solution (1884)

Let `p,q` be relatively prime positive integers. Exactly `(p−1)(q−1)/2` natural numbers below `pq` cannot be written as `pa+qb` with nonnegative integers `a,b`. This is a **count**, not a formula for the largest missing integer.

## Source & Attribution

J. J. Sylvester proposed the question; W. J. Curran Sharp wrote the published solution. The chosen edition is *Mathematical Questions, with their Solutions, from the “Educational Times”*, edited by W. J. C. Miller, vol. 41 (London: Francis Hodgson, 1884), p. 21, no. 7382. [The original printed page, New York Public Library digitization](https://archive.org/details/mathematicalque05unkngoog/page/n150/mode/1up) contains the entire question, example, and signed solution; the following question, no. 1585, is not part of it. The [volume record](https://archive.org/details/mathematicalque05unkngoog) identifies the 1884 source as not in copyright. No scan, transcription, or modern proof is redistributed. The Lean formalization and accompanying files use Apache-2.0.

## Source-to-Lean map

All declarations are in `Papers.curran_sharp_question_7382.Main`, namespace `Papers.curran_sharp_question_7382`.

| Printed claim | Lean declaration |
| --- | --- |
| The factors have step sizes `p,q` and both end at exponent `pq` | `productPolynomial`, `box`, `weight` |
| Each coefficient counts the pairs giving its power; coefficients at opposite ends agree | `coeff_product`, `coeff_reflect` |
| The central term has coefficient two; the two endpoints have coefficient one | `coeff_middle`, `endpoint_coeffs` |
| Substitution of `1` gives the total; excluding the endpoints and double center determines the number of positive represented integers below `pq` | `eval_one`, `positive_count` |
| Sylvester's count, for unrestricted nonnegative coefficients | `mem_gaps`, `gap_count` |
| All nine exceptional integers when `p=4,q=7` | `printed_gaps` |

The polynomial is literal, over the natural numbers. Reflecting a term-index pair `(i,j)` to `(q−i,p−j)` proves coefficient symmetry. Coprimality makes the exponent map injective strictly below `pq`, including when one generator is 1. The natural number 0 is represented and is not a gap.

There is a small typographical issue in the printed list of the three excluded exponents: its first term appears as `x¹`. The polynomial starts with the constant `x⁰=1`; the printed argument's subtraction of four removes that constant, two copies at the midpoint, and one copy at the upper end. The Lean endpoint statement uses degrees `0` and `2pq`; it does not assume a unit coefficient of `x¹`.

## Verification

Run `lake build` from this directory with the pinned Lean toolchain. The Lean source declares no additional axioms or research claims. AI assistance is disclosed in `formalization.yaml`. No historical-author endorsement is claimed.
