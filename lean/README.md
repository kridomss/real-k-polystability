# Selected Lean proofs for Real K-Polystability and Constant Scalar Curvature

This supplement checks selected statements in the [manuscript](../paper/main.pdf). **Theorem 1.1 is not formalized.** The geometric inputs to the last three sections below are proved or cited in the paper. The code was prepared with OpenAI Codex.

## Reproducing the checks

Use Lean 4.36.0 with Mathlib at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The included Lake manifest pins all dependencies. With Elan and access to the dependency repositories, run these commands in the directory containing `lakefile.toml`.

```sh
lake exe cache get
lake build RealK
lake env lean Audit.lean
```

In an existing project with exactly these dependencies, place `RealK.lean` in the project root and run `lake env lean RealK.lean` to check the proofs without building a new library. No manuscript source, Python, or computer algebra output is required by Lean. `Audit.lean` requires the compiled module.

The recorded check used Lean 4.36.0 on Windows with locally cached dependencies at the pinned revisions. `axioms.txt` records the output of the audit of every public theorem. Only `propext`, `Classical.choice` and `Quot.sound` occur. These declarations use no admitted proofs, project-specific axioms or native decision procedures. The audit concerns proof dependencies. To see each theorem's hypotheses, inspect its statement in [RealK.lean](RealK.lean).

## Guide to the statements

The namespace is `RealK`. References follow the numbering in the [LaTeX source](../paper/main.tex).

### 1. Limiting calculations in Section 3.1

- `monomial_hinge` evaluates the oriented integral in the proof of Lemma 3.1 for any real lower limit and any natural exponent. `beta_one`, `beta_two` and `scaled_moments` establish the two moment formulas.
- `moment_formula` and `moment_matrix` compute the two nontrivial rows in (3.8) from real integrals. In `moment`, the last three arguments are the **squares** of the retained parameters. The first and fourth rows are specified as in the manuscript.
- `determinant`, `solve_limit` and `weights_positive` prove that this matrix has determinant −16/24255 and that its system has the unique positive solution (19/24, 49/20, 189/80, 19/48).
- `limiting_density`, `density_bound`, `hessian_value` and `hessian_pos` verify the limiting density, its positive lower bound, and the value and positive definiteness of the limiting quadratic form at the origin in (3.10). They do not differentiate the original polytope functional.

### 2. From a limiting matrix to positive rational solutions

`limit_solution` and `eventual_positive_rational` prove a perturbation result. **Inputs** are convergence of the scaled matrices and right-hand sides, and, for rationality, a representation by real row operations on rational systems. **Output** is convergence of the solutions and eventual existence of a positive rational solution unique over the reals. The manuscript derives the coefficient limits from (3.6)–(3.7). The code does not construct these finite-parameter systems or prove the required convergence for them.

### 3. The square and its irrational direction

- `scale_bound`, `weight_pos` and `four_reflections` address the finite weight in (3.2). For every integer N at least 4, the weight p is positive on the square and the four candidate reflections fail at explicit boundary points. This bound on N applies only to these tests.
- `cancel_term` proves the per-factor identity in (3.4). `kernel_sign` checks the signs in the interior of (3.9). The extension to all convex functions and the characterization of zeros in Proposition 3.2 remain outside the formalization.
- `slope_irrational` and `slope_bounds` prove irrationality of the small root, its location in the open unit interval, its quadratic equation, and the relation to the other root for each integer N at least 3.

### 4. The arithmetic step in Lemma 3.6

`GridData` models finite blocks of integer entries, each bounded below by its ideal real value. `GridEstimate` requires arbitrarily small total absolute mean error relative to the square of the degree, with at least a fixed positive multiple of that many pairs. Each endpoint map is injective. The two maps may have overlapping images.

`block_rounding`, `sum_endpoint`, `pairs_of_grid` and `integral_of_small_pairs` pass from this information to an integral increment. `rigidity_from_grids` applies this to the four increments from the two sides. It proves that the jump coefficient vanishes. It does **not** assume that the slopes are integral. The geometric source of the estimates, including Proposition 3.4 and Lemma 3.5, is not formalized.

### 5. Comparison in Proposition 3.7

`remove_ceiling` removes rounding by testing all positive powers. For `effective_difference`, divide each vertical coefficient by the corresponding fibre multiplicity and divide negative vanishing orders by degree and multiplicity. The theorem deduces the coefficientwise inequality from domination of the maxima and the existence of arbitrarily close perturbations attaining a maximum at each prescribed prime. The existence of the exposing sections, the negativity lemma and the isomorphism of the models are not established in Lean.

### 6. The obstruction in Section 3.6

`reducedJ_eq` evaluates the infimum over **all rational twists** for a centred probability measure on the square. `uniform_lower` proves a positive lower bound for slopes of absolute value at most one, assuming full support, by integrating the common minorant max(x − |y|, 0). This gives a direct alternative to the limiting lower bound in (3.30).

`failure_of_uniformity` rules out a uniform positive constant on all rational slopes in (0,1) for a real profile continuous at the small root and vanishing there. The intended profile is the polynomial in (3.6) divided by the total mass of p. Its identification with the normalized Futaki invariant, the geometric formula for the reduced J-functional and the implication from cscK existence to uniform stability remain external inputs.
