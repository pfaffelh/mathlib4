# Discrete probability: plan of pull requests

This file lives only on the branch `pfaffelh_discrete_probability` and is not part of any pull request.
Last update: 2026-12-29.

**Status:** `merged`, `review` (open, ready), `draft` (open, waits for its predecessor),
`prototype` (proved on this branch, no pull request yet), `todo` (not written yet).

**Steps** refer to the roadmap. **Lines** are rounded, and are estimates (`~`) unless there is a pull request.
Paths are relative to `Mathlib/`. `Distributions/` stands for `Probability/Distributions/`,
`DiscreteMeasure/` for `MeasureTheory/Measure/DiscreteMeasure/`.

| Status | merged | review | draft | prototype | todo |
|---|---|---|---|---|---|
| Number | 2 | 1 | 2 | 17 | 10 |

| No. | Step | Content | File | Needs | Lines | Status | PR |
|---|---|---|---|---|---|---|---|
| 1 | 1 | `dirac_bind₀`, `dirac_compProd` | `MeasureTheory/Measure/GiryMonad` and others | – | – | merged | [#46965](https://github.com/leanprover-community/mathlib4/pull/46965) |
| 2 | 1 | `Measure.discrete`, `Measure.IsDiscrete` | `DiscreteMeasure/Defs` | 1 | 200 | merged | [#34138](https://github.com/leanprover-community/mathlib4/pull/34138) |
| 3 | 1 | Basic properties | `DiscreteMeasure/Basic` | 2 | 230 | review | [#47136](https://github.com/leanprover-community/mathlib4/pull/47136) |
| 4 | 1 | Countably many measurable points | `DiscreteMeasure/Countable` | 3 | 220 | draft | [#47137](https://github.com/leanprover-community/mathlib4/pull/47137) |
| 5 | 1 | `map`, `bind`, `join`, products | `DiscreteMeasure/Monad` | 4 | 250 | draft | [#47029](https://github.com/leanprover-community/mathlib4/pull/47029) |
| 6 | 1 | `IsDiscrete.bind_comm`, `map_bind`, `bind_map` | now in `DiscreteMeasure/Do` | 5 | ~60 | prototype | |
| 7 | 2 | Integrability and Bochner integral for `discrete p x` | `DiscreteMeasure/Integral` | 4 | ~150 | todo | |
| 8 | 2 | Real weights | `DiscreteMeasure/Integral` | 7 | ~100 | todo | |
| 9 | 3 | Poisson distribution by `discrete` | `Distributions/Poisson/Basic` | 8 | ~100 | todo | |
| 10 | 3 | Geometric distribution by `discrete` | `Distributions/Geometric` | 8 | ~100 | todo | |
| 11 | 3 | Bernoulli and binomial distribution as `discrete` | `Distributions/Bernoulli`, `Distributions/Binomial` | 4, [#37794](https://github.com/leanprover-community/mathlib4/pull/37794) | ~100 | todo | |
| 12 | 3 | `uniformOfFinset` as `discrete` | `Distributions/Uniform` | 4 | ~50 | todo | |
| 13 | 4 | `do`-notation and normalisation tactic (optional) | `DiscreteMeasure/Do` | 6 | ~80 | prototype | |
| 14 | 5 | σ-algebra on `List` | `MeasureTheory/MeasurableSpace/List` | – | ~140 | prototype | |
| 15 | 5 | σ-algebra on `Multiset` | `MeasureTheory/MeasurableSpace/List` | 14 | ~60 | prototype | |
| 16 | 5 | Number of sub-multisets with given counts | `Combinatorics/Enumerative/SubMultiset` | – | ~120 | prototype | |
| 17 | 5 | Uniform distribution on a multiset, `ofMultiset` | `Distributions/OfMultiset` | 6 | ~120 | prototype | |
| 18 | 5 | Independent draws, `iidList` | now in `Distributions/Multinomial` | 6, 14 | ~80 | prototype | |
| 19 | 5 | `iidList` as image of `Measure.pi` under `List.ofFn` | with no. 18 | 18 | ~80 | todo | |
| 20 | 6 | Multivariate hypergeometric distribution: definition, masses | `Distributions/Hypergeometric` | 15, 16, 17 | ~100 | prototype | |
| 21 | 6 | Hypergeometric distribution: marginals, masses (**target 2**) | `Distributions/Hypergeometric` | 20 | ~80 | prototype | |
| 22 | 6 | Successive draws without replacement, `drawList` | `Distributions/Hypergeometric` | 20 | ~80 | prototype | |
| 23 | 7 | Binomial distribution: recursion, sums, thinning (**target 1**) | `Distributions/Binomial/Thinning` | 6 | ~130 | prototype | |
| 24 | 7 | Geometric distribution: recursion, number of trials | now in `Distributions/NegativeBinomial` | 23 | ~100 | prototype | |
| 25 | 7 | Negative binomial distribution | `Distributions/NegativeBinomial` | 24 | ~120 | prototype | |
| 26 | 7 | Multinomial distribution: definition, recolouring, merging | `Distributions/Multinomial` | 18 | ~110 | prototype | |
| 27 | 7 | Multinomial distribution: marginals, relation to binomial | `Distributions/Multinomial` | 23, 26 | ~60 | prototype | |
| 28 | 7 | Multinomial distribution: masses | `Distributions/Multinomial` | 26 | ~80 | prototype | |
| 29 | 7 | Poisson distribution: splitting and thinning, two colours | `Distributions/Poisson/Thinning` | 23 | ~90 | prototype | |
| 30 | 7 | Poisson distribution: splitting, finitely many colours | `Distributions/Poisson/Thinning` | 28, 29 | ~100 | todo | |
| 31 | – | Random variables (`HasLaw`): binomial, multinomial, Poisson | files of the distributions | 27, 29 | ~100 | todo | |
| 32 | – | Random variables (`HasLaw`): geometric, negative binomial, hypergeometric | files of the distributions | 21, 25 | ~100 | todo | |

## Remarks

* No. 14 and 16 need none of the other pull requests, so they can be opened at any time.
* No. 13 is optional. The prototypes use `do_rand` in definitions and statements. Without it, they are written with
  `bind` and `dirac`, which is the same term.
* No. 23: `binomial_add` overlaps with [#37794](https://github.com/leanprover-community/mathlib4/pull/37794).
  Once that is merged, compare the two and keep one.
* No. 6, 18 and 24 have to be moved out of the file they are in now.
