# Cantor: a diagonal word and a larger cardinal

**Source version:** The [1892 Berlin printing, pp. 75–78](https://gdz.sub.uni-goettingen.de/download/pdf/PPN37721857X_0001/PPN37721857X_0001.pdf#page=84) of the paper presented in 1891; see [formalization.yaml](formalization.yaml).

Cantor constructs a missing binary sequence for every proposed list: the new sequence disagrees with row n in position n. He then varies the index set itself. The indicator functions of single points embed the index set into its binary function space, while the same diagonal construction rules out any enumeration of that function space by the index set.

## Source & Attribution

Georg Cantor, *Ueber eine elementare Frage der Mannigfaltigkeitslehre*, Jahresbericht der Deutschen Mathematiker-Vereinigung, vol. 1 (1890–91), pp. 75–78. The paper was presented in Halle in 1891 and printed by Georg Reimer in Berlin in 1892; both dates appear in bibliographies. The original German work is public domain (1892 publication; author died in 1918). No scan or modern translation is redistributed. This Lean formalization was written with AI assistance and is not author-endorsed.

## Source map

All declarations are in [Diagonal.lean](Papers/cantor_elementare_frage/Diagonal.lean) under the namespace `Papers.cantor_elementare_frage`.

| Source | Lean declarations | What is checked |
| --- | --- | --- |
| p. 75, earlier interval result | `real_interval_omitted` | Every sequence of reals omits an interior point of each nondegenerate real interval. |
| p. 76, three example words and the quoted proposition | `printed_words`, `antiDiagonal`, `diagonal_disagrees`, `diagonal_unique`, `binary_sequence_omitted` | The two constant words and the alternating word are distinct; the coordinate-by-coordinate rule constructs a word outside an arbitrary list. |
| p. 77, the functions supported at exactly one point | `marker`, `marker_injective`, `range_marker`, `singletonEquiv` | The marker injection has exactly the range described by Cantor and gives a bijection onto it. |
| p. 77, varying the parameter in a two-variable function | `column_omitted`, `binary_cardinal_gt`, `unit_interval_example`, `no_greatest_cardinal` | The function constructed from the diagonal is no column; the two bounds give strict cardinal growth for any index type, and in particular for the closed real unit interval. |
| pp. 77–78, remarks citing the 1883 *Grundlagen* | `cardinals_well_ordered`, `least_greater_cardinal`, `least_greater_family` | The order of cardinals in each universe is a well-order. A single cardinal, and any nonempty small family of cardinals, has a least strict upper cardinal. |

## Formalization Notes

- The symbols m and w are encoded by `false` and `true`. Sequences start at index zero instead of one; the alternating example still begins with m. In the general two-variable array φ(x,z), varying x with **z fixed** picks out a column. No injectivity is assumed of the list.
- Uniqueness applies to the rule “differ at every diagonal coordinate,” not to the set of all omitted functions. Binary-valued means that all values lie in the two-element type, not that each function uses both values. The singleton characterization and diagonal conclusion also hold for an empty index type.
- The opening interval observation is a result recalled from 1874, not a separate proof in this paper. Here its modern proof uses Baire category in the real line; the central two-symbol diagonal argument does not use that lemma.
- The closing order claims are also recalled rather than proved in the paper. In Lean they concern `Cardinal.{u}` in a fixed universe and small index types, not a set of cardinals of every size. The least upper cardinal *strictly* larger than every member is the supremum of the successors; for a sequence without a greatest term one must not replace it by the successor of its supremum. No mathematical assertion is assigned to the philosophical closing comments.
- Mathlib already proves the modern cardinal formulation (`Cardinal.cantor`) and the powerset diagonal theorem (`Function.cantor_surjective`). This package instead records the original binary witness, its precise disagreement, the singleton-function bijection, and the real-interval specialization using Mathlib’s existing order and topology APIs. It is not a new result in cardinal arithmetic.
