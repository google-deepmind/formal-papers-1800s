# Lamé on triangulations of a convex polygon (1838)

**Source version:** 1838 printed article, pp. 505–507; see [formalization.yaml](formalization.yaml).

## Source & Attribution

Gabriel Lamé, letter to J. Liouville, *Journal de mathématiques pures et appliquées*, 1re série, 3 (1838), 505–507. [NUMDAM catalogue and BnF scan](https://numdam.org/item/JMPA_1838_1_3__505_0/). The printed letter is dated Paris, 25 August 1838. Liouville’s editorial footnote on p. 505 credits Segner with (1), associates (3) with Euler, and mentions a factorial argument by Terquem. The subject here is Lamé’s comparison of two combinatorial counts, not priority for the formulas. This is an independent Lean formalization of its mathematical text. No scans or translated text are distributed. The source is in the public domain; the implementation follows the period repository’s Apache 2.0 license.

## From the paper to Lean

The vertices have fixed cyclic labels. A triangulation is not a binary tree modulo an unspecified correspondence: `geometryEquiv` preserves the *entire finite set of diagonals* in the canonical `TauCeti.Polygon.triangulations` model. Two diagonals cross precisely when their endpoints strictly interlace. No Euclidean realization or quotient by rotations is needed.

| Source passage | Formalization |
| --- | --- |
| §I, pp. 505–506: the triangle on a chosen side, sorted by its third vertex | `side_recurrence` in `Model.lean`: the convolution for the canonical polygon counts. It reuses the published TauCeti proof by decomposition at the actual apex. The two-vertex side has count one. |
| §II, pp. 506–507: groups associated to a specified diagonal | `Coordinates.lean` and `Cut.lean`: `classify_chord`, `cutEquiv` and `card_active`; the inverse joins the actual sets of diagonals and reinstates the common chord. `side_incidence_total` gives the intermediate edge-incidence identity on p. 506. `fixed_fibre` is the product for each fixed diagonal, for every starting position and every admissible arc length. `incidentEquiv` and `fixed_vertex_fibre` enumerate the groups at each specified vertex, also when the chord wraps past vertex zero. `incidence_at_vertex` gives the common sum with multiplicity: the groups at one vertex need not be disjoint. |
| §II, display (2): every triangulation has `n−3` active diagonals, each marked at two endpoints | `diagonal_incidence` counts actual triangulation–diagonal flags; `vertex_recurrence` pairs complementary arc lengths to count both endpoints. This is not deduced from the closed form for the Catalan numbers. |
| §III, p. 507, display (3) | Remove the first and last summands of (1) and substitute (2). `successive_triangulations` states the result without division: `n * P (n+1) = (4*n-6) * P n` for every `n ≥ 3`. |

## Formalization Notes

The side recurrence starts with the triangle. Formula (2) assumes `n ≥ 4`, precisely where its printed denominator does not vanish. The triangle case of (3) is checked independently. On p. 507, the repeated expansion immediately after “et la seconde (2)” ends in `P_{n+1}P₃`; display (2) just above ends in `P_{n−1}P₃`. The formal sum uses the latter, as forced by the complementary subpolygons and by the previous display. Lamé’s numbered conclusions are unchanged.

The existing [PaperLib polygon development](https://github.com/google-deepmind/formal-papers/blob/v4.37.0/PaperLib/Combinatorics/Polytope/PolygonTriangulation/Basic.lean) and the rooted split in TauCeti are related work. Here the explicit labelled inside/outside maps are used to count *all* physical diagonal flags in the model, not just to obtain the Catalan count.

## Verification

Run `lake build` with the pinned dependencies. Yuanhongde Wang used OpenAI GPT-6.2 Astra (Max) to produce this formalization. It is not reviewed or endorsed by the original author.
