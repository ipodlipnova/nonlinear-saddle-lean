# Guide to the formalization

Page numbers refer to the 20-page manuscript v2. Names in the table are relative to their enclosing namespaces. Search [Check.lean](Check.lean) for the exposed signatures.

| Item | Page | Claim | Main declarations |
|---|---:|---|---|
| 2.1 | 3 | Oracle classes and bounds | [Instance](Saddle/Instance.lean), [Full](Saddle/FullField.lean) |
| 2.2 | 3 | Three budgets on one execution | [Trace.Finite.separate](Saddle/TraceEuclidean.lean), [Multi.first_separate](Saddle/TraceActual.lean) |
| 2.3 | 3 | Full cost and exact boundary case | [Trace.Finite.full](Saddle/TraceEuclidean.lean), [paper_full](Saddle/TracePaper.lean), [one_call](Saddle/TraceExact.lean) |
| 2.4 | 3–4 | Known quadratics and free objective calls | [coupling](Saddle/TraceEuclidean.lean), [paper_G](Saddle/TracePaper.lean), [price_G](Saddle/TracePrice.lean), [simulations](Saddle/PartialPrice.lean) |
| 2.5 | 4 | Individual objective costs | [price_f and price_g](Saddle/TracePrice.lean) |
| 2.6 | 4 | Common smoothness for the full objective | [common and common_price](Saddle/TraceLimits.lean) |
| 3.1 | 4–5 | Removing the strong quadratic | [remove_lip](Saddle/RemoveQuadratic.lean) |
| 3.2 | 5 | Uniform algorithm for both scales | [solve_all](Saddle/TraceUniform.lean), [rank_le_four](Saddle/Budgets.lean) |
| 3.3 | 5–6 | Relative residual with bounded cost | [relative_budget](Saddle/TraceResidual.lean) |
| 4.1 | 8 | Contraction and step construction | [contraction_at_ceil](Saddle/Energy.lean), [outer_step](Saddle/TraceOuter.lean) |
| 5.1 | 9 | Base algorithms for one or two terms | [halve](Saddle/TraceTerms.lean) |
| 5.2 | 9 | Small cross bound | [small](Saddle/TraceLink.lean) |
| 6.1 | 11 | Smooth hidden interaction | [paper_hidden](Saddle/PaperGeometry.lean) |
| 6.2 | 12 | Local block with controlled curvature | [paper_local](Saddle/PaperLocal.lean) |
| 7.1 | 13 | Chain and support growth | [paper_chain](Saddle/PaperGeometry.lean) |
| 8.1 | 14 | Deterministic resisting oracle | [two_completions and weighted_resisting_oracle](Saddle/Resisting.lean) |
| 9.1 | 16 | Random stopping, accuracy criteria and expected cost | [paper_full](Saddle/TracePaper.lean), [joint_iff_finite](Saddle/TraceJoint.lean), [criterion_iff](Saddle/TraceCanonical.lean) |
| 9.2 | 16–18 | Local agreement before arbitrary embeddings | [paper_cut](Saddle/CutPaper.lean) |
| 9.3 | 18–19 | Layered rotations and the actual stopped output | [layered_tail](Saddle/BandPaper.lean) |

## Reading notes

* [no_root](Saddle/TraceLimits.lean) states an explicit obstruction to replacing the diagonal maximum by its square root.
* [seek_meas](Saddle/TraceSkip.lean) handles intervening free queries. The upper algorithm is deterministic and ignores the seed. The rules are jointly measurable in the seed and every finite history.
* The two partial-gradient simulations bound their **total** cost. They do not prove a separate lower bound for each partial gradient.
* The inner solver is a hypothesis of Lemma 3.3. The recursive construction discharges it in the final upper bounds.
* In Lemma 9.2, `cut k` keeps the first $k$ coordinates. For the zero-based indexing of the paper it corresponds to $P_{k-1}$. In Lemma 9.3 the lower bound is evaluated at the first stopped output. Both geometric lemmas are checked separately, and the final lower bounds use specializations to the hard families.
* Lower bounds may use equal block dimensions and a zero start. Upper bounds allow unequal dimensions and arbitrary starts.
