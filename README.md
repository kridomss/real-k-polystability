# Real K-Polystability and Constant Scalar Curvature

**This repository has been archived.**
The code for this project has been migrated to the unified repository *kridomss/lean-playground*, under the *lean-playground/tree/main/eigensection-zeros* directory. This repository is retained only as a historical archive.

*An irrational slope in a two-dimensional moment polytope*

[Read the paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Guide to the Lean proofs](lean/README.md) · [Exact computations](computations/check_weights.py)

The paper constructs a smooth polarized projective tenfold for which the generalized Futaki invariant is nonnegative on normal test configurations with relatively semiample real polarizations. Equality holds precisely when the ample model is a product. The polarization class admits no constant scalar curvature Kähler metric.

The key example is the convex function $(x-\lambda y)_+$ on a square. Its crease has irrational slope. The paper shows that, in the equality case, the gradients on the two sides must be integral in lattice coordinates. Their difference would have to be normal to the crease, so it must vanish.

## What the code checks

**Theorem 1.1 has not been formally verified.** The Lean proofs cover auxiliary results. The geometric arguments connecting them to the main theorem remain in the paper.

| Manuscript | Lean 4 | Python with SymPy |
| --- | --- | --- |
| Lemma 3.1 | Moment integrals, limiting system and a perturbation argument under explicit hypotheses | Limiting matrix and weights, plus three finite instances of (3.7) |
| Proposition 3.2 | Positivity of the weight, reflection tests and the limiting quadratic form at the origin | Limiting density, differential identity for (3.9) and quadratic form in (3.10) |
| Lemma 3.6 | Arithmetic rigidity assuming the grid estimates | — |
| Proposition 3.7 | Coefficient comparison assuming the stated approximation properties | — |
| Section 3.6 | Rational twists and failure of a uniform bound under the stated analytic hypotheses | — |

The computations and the Lean proofs run independently. The [proof guide](lean/README.md) lists the assumptions of each group of results and links them to the manuscript.

## Reproduce the results

Run each block from the repository root.

### Lean proofs

With Elan installed, use the [pinned Lean toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json). On a fresh installation, allow network access to download the dependencies and the Mathlib cache.

~~~sh
cd lean
lake exe cache get
lake build RealK
lake env lean Audit.lean
~~~

[RealK.lean](lean/RealK.lean) contains the proofs. [Audit.lean](lean/Audit.lean) prints the axiom dependencies of all 46 public theorems. The [recorded output](lean/axioms.txt) lists only `propext`, `Classical.choice` and `Quot.sound`.

### Weights and moment matrix

With a Python virtual environment active, run the following commands. The recorded run used Python 3.14 and SymPy 1.14.0.

~~~sh
python -m pip install -r computations/requirements.txt
python computations/check_weights.py
~~~

The script solves the equations over the rationals. For each finite example it rebuilds $F$ from (3.2) and (3.6) and checks that $(s^2-Ns+1)^2$ divides $F(s)$, so both conjugate roots have multiplicity at least two. Decimal approximations appear only in the [printed results](computations/expected-output.txt). The limiting matrix has determinant $-16/24255$ and the limiting weights are $(19/24,49/20,189/80,19/48)$.

For $N=10$ the fourth weight is negative. For $N=100$ and $N=1000$ all four weights are positive. These examples illustrate why Lemma 3.1 concerns sufficiently large $N$. They do not establish a threshold.

### Manuscript

With pdfLaTeX and `latexmk` installed, run

~~~sh
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build main.tex
~~~

The resulting `paper/build/main.pdf` can be compared with the [archived PDF](paper/main.pdf). The bibliography is included in the source.

## AI assistance

ChatGPT (OpenAI) assisted with the mathematical argument, including the construction of the rational weights, the conjugate equations, the filtration estimates and the equality case. It also assisted with drafting and typesetting. OpenAI Codex helped prepare the Lean proofs, computational checks and documentation. The geometric argument requires independent mathematical review.
