# Cayley's trigonometric determinant and ordered partitions

This formalization covers both results in Arthur Cayley's 1876 note, as
reprinted in 1896 (collected paper 634). See [the source metadata](formalization.yaml).

## Source & Attribution

Arthur Cayley, *Theorems in Trigonometry and on Partitions*,
*Messenger of Mathematics* **5** (1876), pp. 164 and 188. The two results are
printed together in *The Collected Mathematical Papers of Arthur Cayley*,
vol. X (Cambridge, 1896), p. 16. The [digitized page](https://rcin.org.pl/Content/142974/PDF/WA35_168890_12807-10_Art634.pdf)
shows the formula and all eight compositions of 7.
The [Institute of Mathematics of the Polish Academy of Sciences](https://rcin.org.pl/dlibra/publication/168890/edition/142974)
marks this source public domain. The [Cambridge reprint](https://doi.org/10.1017/CBO9780511703768.006)
identifies the same paper. No manuscript or scan is included. The formalization
and documentation are released under Apache-2.0.

## Source-to-Lean map

The declarations are in `Papers.cayley_trigonometry_and_partitions`.

| Source, collected p. 16 | Lean declaration |
| --- | --- |
| First display, six real angles with zero sum and a vanishing determinant | [`trigonometric_determinant`](Papers/cayley_trigonometry_and_partitions/Trigonometry.lean) |
| Second paragraph, ordered partitions with every part at least 2 | [`u`, `counted_iff`](Papers/cayley_trigonometry_and_partitions/Partitions.lean) |
| Each displayed term is the sum of its two predecessors | `partition_recurrence` |
| All eight printed counts from index 2 through 9 | `printed_sequence` |
| All eight ordered partitions of 7, as an equality of finite sets | `printed_seven` |

## Formalization notes

- In the first display the three sine factors are multiplied: they form the
  first **column** of a three-by-three matrix. The other columns are cosine
  and sine. The proof decomposes a triple product into first and third
  harmonics. The first-harmonic terms are linear combinations of the last
  two columns; the remaining terms cancel in pairs after product-to-sum.
  There is no assumption that the angles are distinct, and no division by
  an angle-dependent expression.
- Cayley's second paragraph distinguishes `[5,2]` and `[2,5]`: “partition”
  here means composition. The proof reuses the existing PaperLib
  [`CompositionWithoutOne` module](https://github.com/google-deepmind/formal-papers/blob/v4.37.0/PaperLib/Combinatorics/Enumerative/CompositionWithoutOne.lean).
  The recurrence covers every index where two predecessors exist using the
  usual extension to one empty composition of 0 and no admissible composition
  of 1. The printed enumeration is checked as sets of actual block lists.
