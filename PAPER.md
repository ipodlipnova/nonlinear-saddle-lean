# Guide to the formalization

The table retains the original numbering and page references of the 20-page manuscript. For Theorem 9.1 it also lists the concluding argument. Lean names are relative to their enclosing namespaces. Search [Check.lean](Check.lean) for the exposed signatures.

| Item | Page | Claim | Main declarations |
|---|---:|---|---|
| 2.1 | 3 | Oracle classes and bounds | [Instance](Saddle/Instance.lean), [Full](Saddle/FullField.lean) |
| 2.2 | 3 | Three budgets on one execution | [Trace.Finite.separate](Saddle/TraceEuclidean.lean), [Multi.first_separate](Saddle/TraceActual.lean) |
| 2.3 | 3 | Full cost and exact boundary case | [Trace.Finite.full](Saddle/TraceEuclidean.lean), [paper_full](Saddle/TracePaper.lean), [sharp](Saddle/Minimax.lean), [sharp_max](Saddle/MaxForm.lean), [one_call](Saddle/TraceExact.lean) |
| 2.4 | 3–4 | Known quadratics and free objective calls | [coupling](Saddle/TraceEuclidean.lean), [paper_G](Saddle/TracePaper.lean), [price_G](Saddle/TracePrice.lean), [simulations](Saddle/PartialPrice.lean) |
| 2.5 | 4 | Individual objective costs for halving | [price_f and price_g](Saddle/TracePrice.lean), extended in [revised Theorem 2.3(b)](#revised-theorem-23b) |
| 2.6 | 4 | Common smoothness for the full objective | [common and common_price](Saddle/TraceLimits.lean) |
| 3.1 | 4 | Removing the strong quadratic | [remove_lip](Saddle/RemoveQuadratic.lean) |
| 3.2 | 5 | Uniform algorithm for both scales | [solve_all](Saddle/TraceUniform.lean), [rank_le_four](Saddle/Budgets.lean) |
| 3.3 | 5–6 | Relative residual with bounded cost | [relative_budget](Saddle/TraceResidual.lean), [level](Saddle/TraceLevels.lean) |
| 4.1 | 8–9 | Contraction and step construction | [contraction_at_ceil](Saddle/Energy.lean), [outer_step](Saddle/TraceOuter.lean) |
| 5.1 | 9 | Base algorithms for one or two terms | [halve](Saddle/TraceTerms.lean), [two](Saddle/TraceSum.lean) |
| 5.2 | 9–10 | Small cross bound | [small](Saddle/TraceLink.lean) |
| 6.1 | 11–12 | Smooth hidden interaction | [paper_hidden](Saddle/PaperGeometry.lean) |
| 6.2 | 12–13 | Local block with controlled curvature | [paper_local](Saddle/PaperLocal.lean) |
| 7.1 | 13–14 | Chain and support growth | [paper_chain](Saddle/PaperGeometry.lean) |
| 8.1 | 14 | Deterministic resisting oracle | [two_completions and weighted_resisting_oracle](Saddle/Resisting.lean) |
| 9.1 | 16, 19 | Random stopping, accuracy criteria and expected cost | [paper_full](Saddle/TracePaper.lean), [sharp_max](Saddle/MaxForm.lean), [joint_iff_finite](Saddle/TraceJoint.lean), [criterion_iff](Saddle/TraceCanonical.lean) |
| 9.2 | 16–17 | Local agreement before arbitrary embeddings | [paper_cut](Saddle/CutPaper.lean) |
| 9.3 | 18–19 | Layered rotations and the actual stopped output | [layered_tail_at and layered_tail](Saddle/BandPaper.lean) |
| 9.4 | 19 | Absolute Euclidean accuracy at fixed radius | [wang_li_lower](Saddle/WangLi.lean), [wl_rate](Saddle/WLRate.lean), [resize](Saddle/WLDilation.lean), [RadiusLaw.expected](Saddle/WLStop.lean) |

## Revised Theorem 2.3(b)

The revised paper combines the old Corollaries 2.4 and 2.5 in Theorem 2.3.
Part (b) extends the old halving result to all $0<\varepsilon\le 1/2$.
For the selected objective, the lower bound is $\sqrt{\kappa}/16384$ for all condition
numbers and $\sqrt{\kappa}\log(1/\varepsilon)/8192$ for $\kappa\ge4$.
See `objectiveRate_base` and `objectiveRate_log` in [ObjectivePrice.lean](Saddle/ObjectivePrice.lean).
All four theorems below are in `Saddle.Hard.Sample.Multi`.

| Paid oracle | Arbitrary deterministic rule | Measurable randomized rule |
|---|---|---|
| $\nabla f$ | [pure_f_rate](Saddle/ObjectivePure.lean) | [price_f_rate](Saddle/ObjectivePrice.lean) |
| $\nabla g$ | [pure_g_rate](Saddle/ObjectivePure.lean) | [price_g_rate](Saddle/ObjectivePrice.lean) |

The dimension is fixed before the method. Each lower bound uses a smooth objective
(`InfDiff`), a known quadratic for the other objective and $G=0$. Each query may return
the value of the queried component along with its gradient. There is no bound on
the number of free queries between paid ones.

* [smooth_f and smooth_g](Saddle/HistoryObjectives.lean) give the one-oracle bounds.
* [Pure.simulation](Saddle/ObjectivePure.lean) preserves the paid count and the output
  for deterministic methods. Their state can be the entire transcript. No measurable
  structure on it is needed. The unit seed in `pure_axis` gives constant cost and error
  for each fixed input.
* For randomized decision rules, [reduction](Saddle/TraceSeparateLower.lean) simulates
  free replies measurably and [actual_price](Saddle/TracePrice.lean) counts paid queries
  up to the actual first stop. The proof of `price_axis` applies
  [criterion_iff](Saddle/TraceCanonical.lean) at the requested accuracy.

## Section 5 and Appendix D

Here the numbering follows the revised manuscript. All names in this section are relative to `Saddle`. The two top-level results are [Sliding.proposition52_fresh](Saddle/SlidingFresh.lean) in `Stochastic` and [Holder.theorem54_fresh](Saddle/BatchedOracle.lean). They take the two response functions and fresh samples as inputs. They give a bound on the expected squared distance in the original weighted norm and separate bounds on the three oracle counts. The sample counts for the two-level method are deterministic. Bounds on its exact queries and on all three sliding counts hold on each path.

| Paper | Formal statement or construction |
|---|---|
| Assumption 5.1 | [Holder.Data](Saddle/Holder.lean), [Holder.Raw](Saddle/HolderOriginal.lean), [Noisy.Fresh](Saddle/BatchedSequence.lean). The variance bound is a second moment of the centered response. |
| Section 5.1 | [Holder.Raw.original_exists](Saddle/HolderOriginal.lean) gives existence and uniqueness, including exponent zero, using [proximal contraction](Saddle/HolderInclusion.lean). [The normalization lemmas](Saddle/HolderNormalize.lean) transform the gradients, variances and error. [The restart sum](Saddle/SlidingBudgetOrder.lean) includes the explicit geometric factor and the endpoint at exponent one. |
| Proposition 5.2 | [SlidingFresh](Saddle/SlidingFresh.lean) gives the result in physical coordinates. [SlidingExecution](Saddle/SlidingExecution.lean) constructs the restarted trajectory, [SlideMeter](Saddle/SlideMeter.lean) counts its calls and [SlidingBudgetTotals](Saddle/SlidingBudgetTotals.lean) bounds the totals. |
| Lemma 5.3 | [Noisy.Run.asymmetric and contraction](Saddle/NoisyRun.lean) prove the two coefficients for the noise. [Step.energy_drop](Saddle/NoisyEnergy.lean) uses stationarity at the saddle, independently of the chosen subgradient at a query. |
| Theorem 5.4 | [BatchedOracle](Saddle/BatchedOracle.lean) combines the sample schedule with [HolderTheorem](Saddle/HolderTheorem.lean). [TwoLevelOrder](Saddle/TwoLevelOrder.lean) handles both block orders. [StochasticStage](Saddle/StochasticStage.lean) gives the factor 703/1440. [Restart](Saddle/Restart.lean) and [StochasticCost](Saddle/StochasticCost.lean) bound the three totals. |
| Section 5.4, Table 4 | [StochasticTable](Saddle/StochasticTable.lean) and [RadiusObjectivePrice](Saddle/RadiusObjectivePrice.lean) give the deterministic contributions for squared error. [StochasticComparison](Saddle/StochasticComparison.lean) checks the smooth specialization, the balanced case, polynomial growth of the extra term and the unbounded residual ratio. |
| Appendix D, scalar model | [HolderSegment](Saddle/HolderSegment.lean), [HolderModel](Saddle/HolderModel.lean) and [HolderSharp](Saddle/HolderSharp.lean) prove the inequality, the exact scalar maximum, its threshold and the stage-length equivalence. |
| Proposition D.1 | [Variance.Method.saddle_D1](Saddle/VarianceSaddle.lean) treats both player orderings. [VarianceActual](Saddle/VarianceActual.lean) identifies expected cost with the number of paid samples before the first stop. |

### Oracle assumptions and proof details

The filtration contains the information available before each draw. The seed at that position is independent of that information. The two oracles may have different seed spaces. [BatchedFresh](Saddle/BatchedFresh.lean) proves conditional moment inequalities for adaptive points from the corresponding fixed-query bounds. [BatchedSchedule](Saddle/BatchedSchedule.lean) allocates disjoint positions to successive batches, and [SlideModelFresh](Saddle/SlideModelFresh.lean) handles almost surely measurable inputs to sliding.

The proof of sliding includes the recursion. [SlideAdapted](Saddle/SlideAdapted.lean) constructs an adapted execution. [SlideRate](Saddle/SlideRate.lean) proves the weak-gap estimate against a fixed comparator. [SlideModelList](Saddle/SlideModelList.lean) and [SlidingBudgetRound](Saddle/SlidingBudgetRound.lean) use sorted budgets and rounded loop lengths for at most three active pairs. [SlidingDispatch](Saddle/SlidingDispatch.lean) treats a zero-variance affine term by one cached query. The [tree evaluation](Saddle/SlideBill.lean) counts one function request and two operator requests per visit. Only the operator of the joint pair incurs a coupling charge.

For the two-level bound, [StochasticInner](Saddle/StochasticInner.lean) constructs the inner program from the deterministic solver. It permits recomputation of the previous coupling value and counts that query. The bounds on the two stochastic gradients retain the constants 33 and 1600. The absolute constant for the exact coupling is conservative.

For Table 4, the fixed-radius deterministic witnesses and the Gaussian witnesses may be different. The uniform budget must dominate both. `Hard.Sample.Multi.objective_budget` combines these inequalities. No lower bound for the Hölder powers below exponent one is asserted.

For Proposition D.1, the [formal proof](Saddle/VarianceBound.lean) uses Gaussian affinity and a finite-horizon induction. It covers arbitrary measurable state, independent initial randomness, free transitions and almost sure termination. It gives the stronger constant 1/4 for the noisy coordinate and derives the stated 1/8 for the full weighted error. The manuscript's proof using relative entropy and Pinsker's inequality has not been separately formalized.

Comparisons with other papers, the open question on simultaneous rates and the numerical experiments remain outside the scope of these proofs.

## Oracle models and minimax bounds

[Minimax.lean](Saddle/Minimax.lean) defines `PaperCheck.minimax` as the infimum of uniform budgets. For each pair of dimensions and each start, the rule and seed law are chosen before the instance. The stopping time must agree with the first stop almost surely. `PaperCheck.sharp` bounds this infimum for each of the three targets in (9.1). The flags permit function values, impose a pointwise cap, or require seed-independent decisions. These rules are measurable. For unrestricted deterministic histories see [HardAt](Saddle/Adversary.lean) and [deterministic](Saddle/Lower.lean). Equal dimensions and zero start suffice for the lower bound.

[MaxForm.lean](Saddle/MaxForm.lean) connects rows 3 and 5 of Table 1 (p. 2) with equation (2.3) and Theorem 2.3 (p. 3). The three results are in `Saddle.PaperCheck`.

* `block_identity` rewrites $L L_{xy}/(\mu_x\mu_y)$ as $\max\{c\sqrt{ab},c^2\}$ for the rescaled value $L=\max\{\sqrt{L_xL_y},L_{xy}\}$. This checks the algebra in the comparison with Wang and Li. Their algorithm and convergence theorem are outside the formalization.
* `max_compare` proves $M\le K\le\sqrt{2}\,M$, where $M=\sqrt{a+b+\max\{c\sqrt{ab},c^2\}}$ and $K=\sqrt{a+b+c\sqrt{ab}+c^2}$. The exact ratio calculation in `ratio_peak` uses $K$.
* `sharp_max` derives both minimax bounds for $M$ from `sharp` and `max_compare` with the same accuracy criteria and parameter regimes.

In the separate model, [seek_meas](Saddle/TraceSkip.lean) handles intervening free queries. The upper algorithm is deterministic and ignores the seed. [Implements](Saddle/TraceProductRun.lean) uses one schedule for all counters. The two partial-gradient simulations apply to their total count.

[Ratio.lean](Saddle/Ratio.lean) covers the exact example $X=Y=D-1$, $c=\sqrt D$ in the introduction (`intro_price`, `intro_no_root`), the asymmetric full coefficient (`uneven`), the interval of strict dominance (`mixed_window`) and the maximum ratio in Section 2 (`ratio_peak`). [no_root](Saddle/TraceLimits.lean) uses a related parameterization with $X=Y=t^4$.

## Upper-bound assumptions

* Lemma 3.1 uses $0<\mu\le L$. [remove_lip](Saddle/RemoveQuadratic.lean) needs only $\mu\le L$ once the two first-order models are supplied.
* In Lemma 3.3, [Stages](Saddle/TraceResidual.lean) gives a halving at each level, uniformly over starts and known shifts. [level](Saddle/TraceLevels.lean) constructs these procedures from the lower-rank solver. [solve_all](Saddle/TraceUniform.lean) discharges the induction hypothesis. For the two-term case see [relative_pair](Saddle/TracePair.lean).

## Lemma 9.3

The paper uses $M+1$ layers, denoted by `m` in Lean. Set $K=2(M+1)(T+1)$, $k=10000K+1$ and $d=K+k$. The code uses `n` for $d$. [layered_tail_at](Saddle/BandPaper.lean) covers every $d\ge10001K+1$ and every unit direction. [layered_tail](Saddle/BandPaper.lean) chooses this dimension and the first coordinate vector.

| Proof step | Main declarations |
|---|---|
| Signed affine gradient, block bounds and rotated saddle | [Layered](Saddle/BandSection.lean), [Layered.controls](Saddle/BandInput.lean), [band_saddle and pole_length](Saddle/BandSaddle.lean) |
| Known quantities and the averaging invariant | [Known, Stable and averaging](Saddle/Orbit.lean), [Ready and adjust](Saddle/Stabilizer.lean) |
| Record a known vector or an equivariant image | [Ready.attach](Saddle/Reveal.lean), [preserve_backward and preserve_forward](Saddle/Moving.lean) |
| Extend the common frame, including a zero residual | [chooseDir](Saddle/Pick.lean), [State.gain](Saddle/Acquire.lean), [State.probe](Saddle/AdaptiveSymmetry.lean) |
| Reflect before recording a direction, then average the orthonormal copies | [swap_invariant](Saddle/Exchange.lean), [State.new_copies](Saddle/AdaptiveSymmetry.lean), [Copies.slot and Copies.small](Saddle/FrameAverage.lean) |
| Recover both gradient components and the value, process the saved output and bound the tail from $T$ | [band_step](Saddle/Tridiagonal.lean), [read_state](Saddle/Transcript.lean), [tridiagonal_tail](Saddle/LayerTail.lean), [stop_output](Saddle/BandPaper.lean) |

In Lemma 9.2, `cut k` keeps the first $k$ coordinates and corresponds to $P_{k-1}$. Lemmas 9.2 and 9.3 are also checked in their general forms. The final lower bounds use specializations to the hard families.

## Corollary 9.4

[Saddle.PaperCheck.wang_li_lower](Saddle/WangLi.lean) fixes the block bounds, the exact Euclidean distance $R>0$ from zero, and $0<\delta\le R/2$ before choosing a dimension. Every measurable rule may use these data. The guarantee is needed only for smooth tasks on that sphere and may use any criterion in (9.1). On some fixed instance the expected cost exceeds $M L/K$ for an absolute $K>0$, with $M$ as in Table 1 and $L=2\log(R/\delta)$ if $\max(a,b,c)\ge4$, otherwise $L=1$.

* [RadiusLaw](Saddle/WLBase.lean) uses the ordinary Euclidean norm for both the initial radius and the output. [WLMixed](Saddle/WLMixed.lean) measures the hidden tail after scaling the target and output. Queries use the original simulation. [WLQuad](Saddle/WLQuad.lean) controls both blocks on the same rotation event. [WLDiag](Saddle/WLDiag.lean) includes the one-layer example.
* [WLRate](Saddle/WLRate.lean) chooses a family before the decision rule. [WLDilation](Saddle/WLDilation.lean) changes all radii in that family by one common factor and transports the whole value-and-gradient history. [WLStop](Saddle/WLStop.lean) handles the first stop and the expected number of queries.
