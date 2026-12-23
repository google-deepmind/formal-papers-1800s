# Lamé's bound for the number of Euclidean divisions (1844)

Gabriel Lamé proved that, for positive integers `a > b`, the number of divisions
that **produce a positive remainder** is strictly less than five times the
number of decimal digits of `b`. This is the convention of the
[original note](https://archive.org/details/comptesrendusheb19acad/page/n882),
not the usual implementation that counts one final exact division.

## Source & Attribution

Gabriel Lamé, *Note sur la limite du nombre des divisions dans la recherche du
plus grand commun diviseur entre deux nombres entiers*, *Comptes rendus
hebdomadaires des séances de l'Académie des sciences* **19** (28 October 1844),
867–870. The [rights record of the original volume](https://commons.wikimedia.org/wiki/File:Comptes_rendus_hebdomadaires_des_s%C3%A9ances_de_l%E2%80%99Acad%C3%A9mie_des_sciences,_tome_019,_1844.djvu#Licensing)
identifies it as public domain. No scan or transcription is redistributed.
The Lean development and documentation are Apache-2.0.

## Source-to-Lean map

All names below belong to `Papers.lame_euclidean_divisions`.

| Original | Formal result |
| --- | --- |
| p. 867: old half-divisor estimate can fail; strict decimal bound | `old_half_bound_fails`, `lame_decimal_bound` |
| p. 868, sequence (1): every preceding term appears in reverse, stopping at 1 | `consecutive_quotient`, `consecutive_trace`, `consecutive_steps` |
| p. 868: four displayed inequalities for the third through sixth terms of a decimal block | `six_term_bounds` (halves expressed without rounding) |
| p. 868: exactly four or five terms of each decimal length | `digit_length_iff`, `four_or_five` |
| p. 869: doubled intervals and quotient-at-least-two gaps | `doubled_interval`, `large_quotient_gap` |
| p. 869: any smaller input before the next Fibonacci threshold admits at most the corresponding number of remainders | `extremal_pair`, `rank_bound` |
| pp. 869–870: example with 1597 and 987 | `printed_example`: complete positive trace, count 14, strict bound 15, older estimate 493 |

## Formalization notes

- [Remainders.lean](Papers/lame_euclidean_divisions/Remainders.lean) defines the
  actual positive-remainder list using ordinary integer division, and proves
  that its last remainder is the gcd (or that the divisor is the gcd if the
  list is empty). A backward Fibonacci induction packages the global
  extremal argument. It does not assume any bound on the quotients.
- [Decimal.lean](Papers/lame_euclidean_divisions/Decimal.lean) formalizes the
  decimal blocks themselves, not just a logarithmic growth estimate. The
  proof checks the strict lower threshold even when it might appear possible
  for a Fibonacci number to equal a positive power of ten. The final digit
  count is the length of Mathlib's actual base-10 digit list.
- The final remainder 1 in the example is obtained from `3 % 2`. An
  implementation which also performs `2 % 1 = 0` records 15 divisions.
  `loopCount_eq_steps_add_one` proves the relation between the two recursive counts.
  An upper bound for that different count is consequently non-strict.

## Build

From this directory, run `lake build` with the supplied Lean toolchain and
locked PaperLib release. AI assistance: OpenAI GPT-6.2 Astra (Max).
