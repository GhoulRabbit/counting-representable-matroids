# Scope of the Lean proofs

[Counting representable matroids](../paper.pdf), version 1.0. There are six proof modules and one aggregate import.

## Lean 4.37.1

A fresh build of all seven files with warnings treated as errors succeeded. The [verification record](verification.txt) lists the source hashes and the axiom dependencies of 13 named statements. All 13 axiom sets match the [Lean 4.19.0 record](https://github.com/GhoulRabbit/counting-representable-matroids/blob/e17b4726bdb458de905e0fe2f70d5f64f8dda79d/lean/verification.txt). The changes in Supports and Swaps adapt local instances and simplification steps. The theorem statements are unchanged.

With Elan, Git and Python 3.11 or later installed, run the following from this directory.

```sh
lake update
lake exe cache get
lake env python -B verify.py --report rerun.txt
```

The [toolchain](lean-toolchain) and [Lake configuration](lakefile.toml) pin Lean and mathlib. The recorded run used the compiler directly and a separate axiom query. The [Python script](verify.py) reproduces those checks in a temporary directory. Compare the seven hashes and 13 axiom sets. The order and formatting of the reports may differ.

## Formal statements and hypotheses

* [Cofactors](RankCount/Cofactors.lean). Given a singular square matrix and the two normalized descriptions of its kernels, `outer_cofactor` identifies every adjugate entry. The statement `first_variation` factors the sum of the determinants with one column replaced. Interpolation supplies the kernel hypotheses in Lemma 5.2 of the paper.
* [Swaps](RankCount/Swaps.lean). The theorem `swap_pivots` deduces linear independence given separating functionals and a nonzero center. Theorems `in_flat` and `regular_bound` bound the number of vectors in a subspace from the independence and incidence hypotheses of Lemma 4.2. The paper exhibits the functionals and multiplies the resulting extension counts.
* [Supports](RankCount/Supports.lean). Theorems `zero_code` and `distinct_supports` encode zero sets of coordinate forms on a finite-dimensional space and bound how many distinct ones can occur. These address the first counting step of Proposition 4.1.
* [Labels](RankCount/Labels.lean). In the second projection, `decode` fixes the labels on an independent active subset given the others and the target. Theorem `collision_count` bounds the bad assignments for one competing core and `many_clear` gives a finite union estimate. The coefficients, active subset, independence and injectivity of the individual label maps are hypotheses.
* [Bounds](RankCount/Bounds.lean). In `sum_competitors` and `assignments_left`, dimension is indexed by j+2 and family size by k+1. Under the per-dimension cardinality bounds, at least half of all assignments survive.
* [Union](RankCount/Union.lean). For a finite family of supports, `support_products` proves the distinct-subset-sums assertion of Proposition 2.1. Each realized support can have a different field of evaluation. The height and monomial counts are in the text.

The theorem statements cover the indicated steps. The global arguments, including the rational-point lemma, the choice of knots, projective recursion, connectivity and asymptotics, remain in the paper. [Exact examples](../check/verify.py) use separate code.
