import Saddle.Orbit
noncomputable section
namespace Saddle.Hard.Rotation
open MeasureTheory Topology Filter
open scoped ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
variable {s t : G → G → Prop}

theorem preserve_forward (A : Kernel s) (h : Stable s)
    (proj : ∀ x, Project (t x)) (le : ∀ x g, t x g → s x g)
    (eq : ∀ x g, s x g → ∀ u, t (g*x) u ↔ t x (g⁻¹*u*g)) : Stable t := by
  apply preserve_step A h
  intro a hm ha ht f hf x
  let P := A.r x
  let Q := proj x
  let U := fun g u ↦ g*Q.cut u
  have hu : Measurable (Function.uncurry U) :=
    measurable_fst.mul (Q.meas.comp measurable_snd)
  have hs (F : G → ℝ≥0∞) (hF : Measurable F) :
      (∫⁻ g, ∫⁻ u, F (U g u) ∂haar G ∂haar G) = ∫⁻ g, F g ∂haar G :=
    doubleAvg U hu hF (fun u ↦ turnR (Q.cut u) hF)
  have hy : Measurable (fun g ↦ P.cut g*x) := P.meas.mul measurable_const
  refine (hs (fun g ↦ f (a (P.cut g*x)*(P.cut g*x))) (hf.comp ((hm.comp hy).mul hy))).symm.trans ?_
  apply Eq.trans _ (hs (fun g ↦ f (P.cut g*x)) (hf.comp hy))
  apply lintegral_congr;intro g
  let b := P.cut g
  let c := b⁻¹*a (b*x)*b
  have hc : t x c := (eq x b (P.mem g) _).mp (ht _)
  have hh (u) : P.cut (U g u) = b*Q.cut u :=
    P.right _ (le _ _ (Q.mem u)) _
  have hx (u) : a (P.cut (U g u)*x) = a (b*x) := by
    rw [hh]
    have ht' : t (b*x) (b*Q.cut u*b⁻¹) :=
      (eq x b (P.mem g) _).mpr (by rw [← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul, mul_assoc,inv_mul_cancel,mul_one];exact Q.mem u)
    have H := ha _ _ ht'
    rw [mul_assoc (b*Q.cut u),inv_mul_cancel_left] at H
    exact H
  have hw (u) : a (P.cut (U g u)*x)*(P.cut (U g u)*x) = P.cut (U g (c*u))*x := by
    rw [hx,hh,hh,Q.left c hc]
    unfold c
    simp only [← mul_assoc,mul_inv_cancel,one_mul]
  simp_rw [hw]
  exact turnL c (f:=fun u ↦ f (P.cut (U g u)*x))
    ((hf.comp hy).comp (hu.comp measurable_prodMk_left))

theorem preserve_backward (A : Kernel s) (h : Stable s)
    (proj : ∀ x, Project (t x)) (le : ∀ x g, t x g → s x g)
    (eq : ∀ x g, s x g → ∀ u, t (g*x) u ↔ t x u) : Stable t := by
  apply preserve_step A h
  intro a hm ha ht f hf x
  let P := A.r x
  let Q := proj x
  let U := fun g u ↦ Q.cut u*g
  have hu : Measurable (Function.uncurry U) :=
    (Q.meas.comp measurable_snd).mul measurable_fst
  have hs (F : G → ℝ≥0∞) (hF : Measurable F) :
      (∫⁻ g, ∫⁻ u, F (U g u) ∂haar G ∂haar G) = ∫⁻ g, F g ∂haar G :=
    doubleAvg U hu hF (fun u ↦ turnL (Q.cut u) hF)
  have hy : Measurable (fun g ↦ P.cut g*x) := P.meas.mul measurable_const
  refine (hs (fun g ↦ f (a (P.cut g*x)*(P.cut g*x))) (hf.comp ((hm.comp hy).mul hy))).symm.trans ?_
  apply Eq.trans _ (hs (fun g ↦ f (P.cut g*x)) (hf.comp hy))
  apply lintegral_congr;intro g
  let b := P.cut g
  let c := a (b*x)
  have hc : t x c := (eq x b (P.mem g) _).mp (ht _)
  have hh (u) : P.cut (U g u) = Q.cut u*b :=
    P.left _ (le _ _ (Q.mem u)) _
  have hx (u) : a (P.cut (U g u)*x) = a (b*x) := by
    rw [hh]
    rw [mul_assoc]
    exact ha _ _ ((eq x b (P.mem g) _).mpr (Q.mem u))
  have hw (u) : a (P.cut (U g u)*x)*(P.cut (U g u)*x) = P.cut (U g (c*u))*x := by
    rw [hx,hh,hh,Q.left c hc]
    unfold c
    simp only [mul_assoc]
  simp_rw [hw]
  exact turnL c (f:=fun u ↦ f (P.cut (U g u)*x))
    ((hf.comp hy).comp (hu.comp measurable_prodMk_left))

end Saddle.Hard.Rotation
