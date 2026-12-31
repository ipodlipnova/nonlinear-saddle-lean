# Nonlinear saddle-point problems in Lean 4

Formal proofs for *Optimal Oracle Complexity of Saddle-Point Problems with Nonlinear Coupling*.
The references below retain the original 20-page manuscript's numbering unless explicitly marked as revised.

Irina Podlipnova, Nhat Trung Nguyen, Ivan Dorofeev, Ivan Fomin, Yuriy Dorn and Alexander Gasnikov.

## What is proved

Consider a smooth strongly convex–strongly concave function on two finite-dimensional Euclidean spaces. One full query returns both components of the signed gradient. Set

$$
a=L_x/\mu_x,\qquad b=L_y/\mu_y,\qquad c=L_{xy}/\sqrt{\mu_x\mu_y}.
$$

The optimal worst-case number of calls to halve the distance in the norm weighted by the two moduli is

$$
\Theta\!\left(\sqrt{a+b+\max\{c\sqrt{ab},c^2\}}\right).
$$

For $F=f+G-g$ with three separate oracles, put $X=L^G_{xx}/\mu_x$, $Y=L^G_{yy}/\mu_y$ and $c=L^G_{xy}/\sqrt{\mu_x\mu_y}$. One deterministic method attains the three bounds simultaneously.

$$
N_f=O(\sqrt{L_f/\mu_x}),\quad N_g=O(\sqrt{L_g/\mu_y}),\quad
N_G=O\!\left(1+\sqrt{\max\{X,Y\}}+c+\sqrt{c\sqrt{XY}}\right).
$$

Each count has a matching worst-case lower bound, possibly on a different instance. A coupling call returns both partial gradients. The lower bound allows known quadratic objectives, exact values, arbitrary query norms and randomized rules with almost-sure stopping. The success probability is at least $2/3$ on each instance and the cost is a worst-case expectation. The dimension may grow with the parameters and accuracy.

Restarts give upper bounds at relative accuracy $0<\varepsilon\le 1/2$. Matching logarithmic dependence is proved for the full oracle when $\max(a,b,c)\ge 4$, and for the coupling when $\max(1+X,1+Y,c)\ge 4$.

The revised Theorem 2.3(b) also gives the individual lower bounds at relative accuracy $\varepsilon$.
Let $\kappa_f=L_f/\mu_x$ and $\kappa_g=L_g/\mu_y$.
For each $i\in\{f,g\}$, even with unlimited calls to the other two oracles,
some smooth instance requires more than

$$
\frac{\sqrt{\kappa_i}}{16384}
\begin{cases}
2\log(1/\varepsilon), & \kappa_i\ge 4,\\
1, & \kappa_i<4
\end{cases}
$$

calls to oracle $i$, in expectation for randomized methods. Each threshold applies separately.
The instances can differ for $f$ and $g$.

The distinction already occurs for unit moduli, full diagonal bounds $D$ and cross bound $\sqrt D$. The general coefficient has order $D^{3/4}$. With known unit quadratics the coupling bounds are $X=Y=D-1$. [`intro_no_root`](Saddle/Ratio.lean) rules out any uniform multiple of $1+\sqrt{D-1}+\sqrt D$ on this family.

## Stochastic and Hölder-smooth terms

The [guide to Section 5 and Appendix D](PAPER.md#section-5-and-appendix-d) uses the revised numbering. For two independently sampled composite oracles and an exact coupling oracle, the proofs cover both [recursive sliding](Saddle/SlidingFresh.lean) and the [two-level method](Saddle/BatchedOracle.lean). They establish weighted mean-square accuracy and separate query counts. [Proposition D.1](Saddle/VarianceSaddle.lean) gives the variance lower bound under adaptive stopping. The question of attaining all three preferred rates at once remains open.

## Read the formal statements

* [Check.lean](Check.lean) expands the main claims and checks declaration types.
* [PAPER.md](PAPER.md) maps the original 20 numbered items and the extension of Corollary 2.5 in the revised Theorem 2.3(b) to the sources.
* [ObjectivePrice.lean](Saddle/ObjectivePrice.lean) treats measurable randomized methods at arbitrary relative accuracy. [ObjectivePure.lean](Saddle/ObjectivePure.lean) treats arbitrary deterministic decisions with no measurability requirement.
* [Minimax.lean](Saddle/Minimax.lean) bounds the infimum of uniform full-oracle budgets over arbitrary pairs of dimensions and starts. [Ratio.lean](Saddle/Ratio.lean) checks the examples and the maximum ratio to the bilinear coefficient.
* [MaxForm.lean](Saddle/MaxForm.lean) gives the bound in Table 1. It checks the coefficient after rescaling, compares it with the sum in (2.3) and transfers both minimax bounds to the maximum form.
* [WangLi.lean](Saddle/WangLi.lean) proves Corollary 9.4 for absolute Euclidean error at a prescribed, known initial distance. The result is a lower bound. The two-sided result in Theorem 2.3 uses the weighted distance.
* [BandPaper.lean](Saddle/BandPaper.lean) gives Lemma 9.3 with an explicit sufficient layer dimension and the actual output at the first stop. The [proof guide](PAPER.md#lemma-93) follows the measure-preserving transformations through the proof.
* [Audit.lean](Audit.lean) rejects new project axioms and checks the transitive axiom dependencies of safe definitions and theorems against `propext`, `Classical.choice` and `Quot.sound`.
* [ProofPath.lean](ProofPath.lean) checks selected dependencies by traversing proof terms. These include the recursive inner solver, measurable rules and symmetries after adaptive queries.

## Reproduce the checks

Use [Elan](https://github.com/leanprover/elan) with Lake, a POSIX shell and Python 3. Run from a fresh checkout. The first run needs network access to fetch Lean and the pinned dependencies.

```sh
sh verify.sh
```

The script checks source hashes, obtains the Mathlib cache, builds with warnings treated as errors, runs the three checks and replays all project modules using `leanchecker` in a separate process. The replay uses the Lean kernel and the imported dependencies. To repeat a check, use the commands in [verify.sh](verify.sh).

Lean is pinned to **4.33.0**. The Mathlib revision is [db584cd6d46c92f209a44c0f1c829460d327499d](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d). Keep the committed Lake manifest. The source checksums cover the proof files, verification scripts and toolchain configuration.

## Scope

Lean checks the formal statements. The correspondence to the paper was reviewed manually. This repository is a mathematical formalization using exact real arithmetic. Literature comparisons and numerical experiments are outside its scope. The guide identifies differences between the formal and written proofs. The manuscript, correspondence, local build products and dependency caches are excluded.
