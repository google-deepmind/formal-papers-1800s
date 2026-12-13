# André’s direct solution of the ballot problem

> This formalization is of the published version of the paper — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

Désiré André, [*Solution directe du problème résolu par M. Bertrand*](https://webspace.ship.edu/msrenault/ballotproblem/French%20Andre.pdf),
*Comptes rendus hebdomadaires des séances de l’Académie des sciences* **105**
(1887), pp. 436–437. The target ends with the probability on p. 437, before
the separate remarks about Roger and Bertrand.

The original article is in the public domain. It predates 1931 in the United
States, and the [BnF lists André’s dates as 1840–1917](https://catalogue.bnf.fr/ark:/12148/cb145235274)
([French copyright term](https://www.legifrance.gouv.fr/loda/article_lc/LEGIARTI000006278937/2026-02-19)).
The scan is not redistributed. This Lean formalization and its documentation
are licensed under Apache-2.0.

## The correspondence

Suppose A wins by *a* votes to *b*, with *a > b*. In an unfavorable counting
order, delete the first vote after which A is not strictly ahead. This is
always a B. Exchange the preceding and following blocks, and retain the
first vote as a label. For example, the two distinct orders

- AAB **B** ABAA, with first vote A, and
- **B** ABAAAAB, with first vote B,

both give ABAAAAB. The label makes the map invertible. For B, put B back
at the front. For A, read from the right until A first has one extra vote:
the suffix is AAB. Move that suffix to the front and insert B after it.

## Results and source map

All local declarations below belong to
`Papers.andre_ballot` in [`Main.lean`](Papers/andre_ballot/Main.lean).

| Original | Lean declaration and scope |
| --- | --- |
| p. 436, sample space and strict lead | `Orders a b` records the two totals. `Adverse a b` restricts to orders that fail strict leadership at some nonempty prefix. |
| p. 436, B-first case and rule 1° | `first_loss`, `Exchange.forward` and `Exchange.counts` verify deletion at the first violation, block exchange, and loss of exactly one B. |
| pp. 436–437, rule 2° | `shortest_positive_suffix`, `suffixStart_append`, `restored` and `Exchange.backward` verify the inverse cut, for every reduced word with more A’s than B’s. |
| pp. 436–437, both directions | `transposition` is an equivalence from `Adverse a (q + 1)` to `Bool × Orders a q`. `transposition_spec` identifies the label with the first vote and the transformation with the two rules. `transposition_symm_apply` gives the inverse on words. |
| pp. 436–437, worked example | `printed_example` evaluates both directions on AABBABAA and ABAAAAB. |
| p. 437, unfavorable count Q | `unfavorable_count` gives 2 binom(a + q, q); `unfavorable_factorial` gives Q · a! · q! = 2(a + q)!, where b = q + 1. |
| p. 437, favorable count P | `combined_count` gives P + Q = binom(a + b, b); `favorable_factorial` gives P · a! · b! = (a − b)(a + b − 1)!. |
| p. 437, probability | `ballot_probability` evaluates the uniform favorable fraction as (a − b)/(a + b) over the rationals. |

## Formalization Notes

- Both directions are explicit functions on words. Their correctness proofs
  depend on `Classical.choice`; we do not claim a choice-free formalization.
- `true` denotes A and `false` denotes B. We reuse PaperLib’s
  [`IsBallotSequence` and `ballotSequences`](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/Enumerative/Ballot.lean#L74-L160)
  and [`LatticePath`](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/Enumerative/CylindricPartition/LatticePath.lean#L283-L314)
  from (0, 0) to (b, a). The favorable path subtype is equivalent to the
  existing finite set by projection to its steps. The sample space counts
  orders, not permutations of individually named voters.
- The reverse search takes the shortest strictly positive suffix. Its first
  step can change the excess by only one, and every proper suffix has
  nonpositive excess. Hence its excess is exactly one, as in rule 2°, and
  each nonempty prefix leads strictly. Conversely these two properties of
  a block force every proper suffix to be nonpositive, independently of the
  block to its left. No reflection or choice of a global minimum is used.
- Q follows from the actual equivalence and
  [`LatticePath.card_add_natCast`](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/Enumerative/UpperLatticePath.lean#L244-L246).
  The factorial identity for P then follows by taking the complement.
  For the final probability we reuse PaperLib’s
  [rational count](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/Enumerative/Ballot.lean#L605-L615) and prove the total nonzero.
  The correspondence is not inferred from either numerical formula.
- Writing b = q + 1 avoids a negative factorial in Q. The equivalence only
  needs q < a, so it also works when the original vote totals tie. The
  election and probability statements require the original strict majority.
  For b = 0 and a > 0 the unique order is favorable.
