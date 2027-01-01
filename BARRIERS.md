# Formalization status

**Proved in the library: all 11 theorems stated in `Challenge.lean`. Remaining barriers: 0. External hypotheses: 0.**

| Theorem | State | Module |
|---|---|---|
| `sharp_testing_offline_and_split_rate` | proved, without extra hypotheses | `Main` |
| `knapsack_testing` | proved, without extra hypotheses | `Knapsack` |
| `knapsack_testing_sharp` | proved, without extra hypotheses | `Sharpness` |
| `offline_knapsack` | proved, without extra hypotheses | `Offline` |
| `offline_knapsack_sharp` | proved, without extra hypotheses | `Sharpness` |
| `sergeev_conjecture` | proved, without extra hypotheses | `Offline` |
| `split_testing` | proved, without extra hypotheses | `SplitBudget` |
| `splitRatio_rate` | proved, without extra hypotheses | `Rate` |
| `maxima_attained` | proved, without extra hypotheses | `Maxima` |
| `testProb_eq_probability` | proved, without extra hypotheses | `Setting` |
| `explainedVariance_eq_variance` | proved, without extra hypotheses | `Setting` |

`AdaptiveDecisionTreesProveSergeevSharpKnapsack/Verify.lean` prints the axioms of each declaration explicitly listed in that
file: the 11 proved library theorems that correspond to the statements in `Challenge.lean`, other library declarations
and the tests in `Sanity.lean`. It does not query the declarations in `Challenge.lean` itself, whose proofs are `sorry`
placeholders. The queried declarations use only `propext`, `Classical.choice` and `Quot.sound`. The package uses no
`native_decide`.

## What is not formalized

Section 7 of `sources/proof.md` reports exact computations for finitely many small trees with the program
`sources/verify.py`. The proof does not use them, and no theorem of this package rests on them.

## What the results leave open

These questions are outside the statements above, and nothing in the package claims an answer.

* The best order of the error |c_S − (1 − e⁻²)/2| is not determined.
* Whether c_S ≥ (1 − e⁻²)/2 for every S ≥ 1 is not determined.
* The threshold S₀ for the split budget is not given explicitly.
* The best constants for a fixed number n of items are not determined.
