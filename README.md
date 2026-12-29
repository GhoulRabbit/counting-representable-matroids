# Counting representable matroids

Zirun Nie, Qiuzhen College, Tsinghua University  
Preprint 1.0 · 18 December 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Preprint page](https://ghoulrabbit.github.io/counting-representable-matroids/) · [Cite this version](https://github.com/GhoulRabbit/counting-representable-matroids/tree/v1.0) · [Lean statements](lean/README.md) · [Exact tests](check/verify.py)

**Lean 4.37.1.** [`lean-v4.37.1`](https://github.com/GhoulRabbit/counting-representable-matroids/tree/lean-v4.37.1) fixes the proof files and toolchain for this check. See [build instructions](lean/README.md) and the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/counting-representable-matroids/tree/e17b4726bdb458de905e0fe2f70d5f64f8dda79d). The manuscript remains at version 1.0. Its statements and the scope of the formalization are unchanged.

## Bounds on the number of representable matroids

How many labelled matroids are representable?

The binary logarithm of the count is **n³/4 − Θ(n² log n)**. This holds both for the union over fields and when the field is prescribed and large in the sense of Pop. Examples include the reals and algebraically closed fields in all characteristics. The paper also gives an explicit sufficient size for finite fields.

Peter Nelson gave the upper bound and [predicted the leading term](https://matroidunion.org/?p=1986). His [Conjecture 4.1](https://arxiv.org/abs/1605.04288) predicts much more, including an asymptotic equivalent for the count itself. The coefficient of the second term, the typical number of nonbases and concentration on the central rank or ranks remain open here.

For rank $r$, put $s=\min(r,n-r)$, $D=(s-1)(n-s)$ and $L=\log_2(\binom{n}{s}/n)$. For $2\le s\le n/2$ the answer on the logarithmic scale is $DL(1+o(1))$, uniformly. In rank $s\ge 3$ fixed the answer is $(s-1)^2n\log_2 n+O_s(n)$ over **every** infinite field, including the rationals. The fixed-rank lower estimate already holds for simple matroids. The varying-rank lower bound uses a rational point on a curve and does not cover arbitrary infinite fields.

## Construction for the lower bound

With four ordinary columns there are six pairs. In one projection, any five corresponding vectors are independent but span the sixth. A direction that kills five therefore kills all six. Extra columns give each pair several completions, encoded in a second projection of a cofactor matrix. For a given linear relation, a basis of the active right factors lets us recover the same number of unknown labels. This keeps almost all competitors out of the chosen span at a cost of only logarithmically many columns.

For small ranks a different construction recycles the points used to specify intersections. It preserves the matroid inside each block, so all the information previously encoded there survives.

## 可表示拟阵的计数

可表示拟阵有多少个？

对带标号的 n 个元素，允许任意域表示，或事先指定实数域、复数域等大域，数目的二进制对数都是 n³/4 − Θ(n² log n)。这给出了 Peter Nelson 对首项的预测。第 4.1 猜想中第二项的精确系数、典型秩与非基数目仍待解决。固定秩至少为三时，有理数域也有匹配到线性误差的估计。

## Reproduction

Run `python -B check/verify.py` with Python 3.11 or later. The only local dependency is [exact.py](check/exact.py). The output is checked against [expected.json](check/expected.json). Keep assertions enabled.

* In the six-pair example the program computes the signed subdeterminants, tests the dependence (4), and checks all six independent families before adding labels. It tests all 192 assignments over each of the rationals and the fields of orders 101, 32 and 27. It checks 3,096 signed cofactors in total.
* A rank-one change of the initial matrix realizes each of the 768 field and pattern pairs. All 9,216 test determinants are computed directly. A separate test uses successive linear solves to cancel the five selected determinants through degree four and checks nonzero linear terms on the seven remaining tests. The small parameters lie outside the stated sufficient bounds.
* In rank three the program checks 256 rational intersections by 8,192 incidence tests. Two of the original blocks contain collinear triples.

[Thirteen Lean theorems](lean/README.md) check parts of the cofactor argument, the two projections, finite counts and the upper bound. The general counting theorems, existence of the knots, curve argument and projective construction are proved in the paper.

For the PDF, run `xelatex -no-shell-escape paper.tex` three times with Times New Roman and TeX Gyre Termes Math installed.

## Citation and work

Zirun Nie (2026). *Counting representable matroids*. Version 1.0. https://github.com/GhoulRabbit/counting-representable-matroids/tree/v1.0

I set the research objective and requested explicit proofs and reproducible checks. Astra, an AI assistant from OpenAI, selected the question, developed the constructions and proofs, searched the literature, wrote the manuscript, and implemented the tests and partial Lean proofs.
