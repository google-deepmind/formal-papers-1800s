# Equal sums of powers in an arithmetic progression

Source version: the 1851 author’s extract, p. 225; see [formalization.yaml](formalization.yaml).

## Source & Attribution

Eugène Prouhet, *Mémoire sur quelques relations entre les puissances des nombres* (extrait par l’auteur), **Comptes rendus hebdomadaires des séances de l’Académie des sciences** 33 (1851), p. 225.

[Original volume, p. 225 (BnF/Gallica)](https://gallica.bnf.fr/ark:/12148/bpt6k29901/f227.item) · [Reproduction of the complete printed extract, slide 5 (Université de Liège)](https://orbi.uliege.be/bitstream/2268/129326/1/RigoSBPM.pdf#page=5).

This package covers the published one-page extract, not a conjectural reconstruction of the longer memoir. The 1851 text is in the public domain. The scan is not redistributed.

| Printed passage on p. 225 | Formal counterpart |
| --- | --- |
| First paragraph: split a sequence of `b^m` terms into `b` equally sized classes whose powers below degree `m` have equal sums; infinitely many sequences | `unique_class`, `positions_card`, `progression_powers`, `infinite_sequences` |
| Second paragraph: every arithmetic progression has this partition; walk around the `b` labels, skipping an extra label at each full turn and again at each higher-order turn | `circle`, `circle_next`, `progression_powers` |
| Third paragraph: displays the sums and sums of squares in an example with three groups of nine terms from 1–27 | `printed_groups`, `printed_moments` |
| Fourth paragraph: for the decimal progression starting at zero, the sum of digits modulo 10 determines the class | `digit_class`, `decimal_classes` |

## Formalization Notes

The number of classes `b` and the depth `m` are positive. The powers in the extract are natural powers `k < m`; `k = 0` expresses equal size, and no claim about negative powers is made. `positions` partitions ordinal positions rather than values: `n` represents the term `a + d * n`. Thus no unstated injectivity of the progression is needed, even for `d = 0`. `infinite_sequences` chooses *strictly increasing* natural-valued progressions, so its infinite family consists of genuinely distinct sequences. The decimal observation applies directly to the values of the ordinary unit-step progression from zero; for arbitrary `a,d`, one must use the digits of the **ordinal** instead. A digit sum in any base at least two is established, and equal moments are derived over a commutative semiring; these are explicit features of the formalization, not claims of separate results in the original.

The equal-moment argument works on fixed-length digit vectors. Upon expanding a degree-`k` power, a product of `k < m` coordinate functions omits some coordinate. A cyclic shift of that *omitted* digit changes the color to any desired color while leaving the product unchanged. The usual base-`b` positional equivalence transports the result back to the progression. No primality or division in the coefficient semiring is required.

## Build
```sh
lake build
```

Formalized with AI assistance by Yuanhongde Wang. The Markdown labels above refer to declarations in `Papers.prouhet_equal_power_sums`.
