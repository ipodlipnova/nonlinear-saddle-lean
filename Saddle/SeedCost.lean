import Saddle.Family
import Saddle.Original

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}


open scoped ENNReal
open Saddle.Hard.Axis
variable {B : Shape} {A : Params}
variable {Ω : Type} [MeasurableSpace Ω] {σ : Measure Ω} [IsProbabilityMeasure σ]

def cost (w : Full (V d) (V d) B) (p : Tree (V d)) := p.total w.reply
def err (w : Full (V d) (V d) B) (r : Pt d) (p : Tree (V d)) :=
  distance B.params (p.run (fun _ ↦ w.reply)) r

theorem trunc_result (w : Full (V d) (V d) B) (p : Tree (V d)) (r : Pt d) :
    distance B.params ((result ∘ resume p) (observations w (nextQuery ∘ resume p) T)) r =
      if cost w p ≤ T then err w r p else distance B.params 0 r := by
  split
  next h => rw [saved p w h];rfl
  next h =>
    have he := (replay p w T).2
    have hc : 0 < (remaining p w T).total w.reply := by
      unfold cost at h
      rw [he];omega
    change distance B.params (result (remaining p w T)) r = _
    generalize remaining p w T = q at *
    cases q with
    | done => simp [Plan.total] at hc
    | ask => rfl

theorem Distribution.expected (D : Distribution d T B ε) (he : 0 < ε) (P : Ω → Tree (V d))
    (hm : ∀ u, Measurable (fun ω ↦ err (D.w u) (D.r u) (P ω)))
    (hn : ∀ u, Measurable (fun ω ↦ cost (D.w u) (P ω)))
    (hs : ∀ u, Stopping.MeetsOne σ (ε*distance B.params 0 (D.r u))
        (fun ω ↦ err (D.w u) (D.r u) (P ω))) :
    ∃ u, ENNReal.ofReal (((T:ℝ)+1)/32) < ∫⁻ ω, (cost (D.w u) (P ω) : ℝ≥0∞) ∂σ := by
  let e := fun z : World d × Ω ↦ err (D.w z.1) (D.r z.1) (P z.2)
  let N := fun z : World d × Ω ↦ cost (D.w z.1) (P z.2)
  let r := fun u ↦ ε*distance B.params 0 (D.r u)
  let cap := fun z : World d × Ω ↦ if N z ≤ T then e z else distance B.params 0 (D.r z.1)
  have he' : Measurable e := measurable_from_prod_countable_right hm
  have hn' : Measurable N := measurable_from_prod_countable_right hn
  have hc : Measurable cap := Measurable.ite (measurableSet_le hn' measurable_const) he'
    (measurable_from_prod_countable_right fun u ↦ show Measurable (fun _ : Ω ↦ distance B.params 0 (D.r u)) from measurable_const)
  refine Stopping.expected_lower (μ:=law d) (r:=r) (T:=T) (σ:=σ) (e:=e) (N:=N)
    (measurable_of_countable r) (fun u ↦ mul_pos he (D.pos u)) he' hc hn' ?_
    (fun z hz ↦ if_pos hz) hs
  intro ω
  have h := D.failure (nextQuery ∘ resume (P ω)) (result ∘ resume (P ω))
  simp only [trunc_result] at h
  exact h

def validCost (A : Params) (w : Instance (V d) (V d) A) (p : Tree (V d)) :=
  p.count (Instance.oracle A w) 2
def validError (A : Params) (w : Instance (V d) (V d) A) (r : Pt d) (p : Tree (V d)) :=
  distance A (p.run (Instance.oracle A w)) r

def Reliable (A : Params) (ε : ℝ) (σ : Measure Ω) (P : Ω → Tree (V d)) :=
  ∀ (w : Instance (V d) (V d) A) (r : Pt d), w.f = quad A.μx → w.g = quad A.μy →
    SaddleAt w.objective r →
      Measurable (fun ω ↦ validError A w r (P ω)) ∧
      Measurable (fun ω ↦ validCost A w (P ω)) ∧
      Stopping.MeetsOne σ (ε * distance A 0 r) (fun ω ↦ validError A w r (P ω))

theorem Distribution.charge (D : Distribution d T (combined A) ε) (he : 0 < ε)
    (P : Ω → Tree (V d)) (hp : Reliable A ε σ P) :
    ∃ w : Instance (V d) (V d) A, w.f = quad A.μx ∧ w.g = quad A.μy ∧
      ENNReal.ofReal (((T:ℝ)+1)/32) < ∫⁻ ω, (validCost A w (P ω) : ℝ≥0∞) ∂σ := by
  let Q := fun ω ↦ (P ω).emulate (combined A)
  have hu (u) := hp (loosen (D.w u)) (D.r u) rfl rfl
    (show SaddleAt (D.w u).separate.objective (D.r u) by
      rw [Full.same_objective];exact (D.saddle u).unique.1)
  have h1 (u) : (fun ω ↦ err (D.w u) (D.r u) (Q ω)) =
      (fun ω ↦ validError A (loosen (D.w u)) (D.r u) (P ω)) := by
    funext ω;unfold Q;rw [err, (Plan.emulate_exact (D.w u) (P ω)).1];rfl
  have h2 (u) : (fun ω ↦ cost (D.w u) (Q ω)) =
      (fun ω ↦ validCost A (loosen (D.w u)) (P ω)) := by
    funext ω;exact (Plan.emulate_exact (D.w u) (P ω)).2
  obtain ⟨u,h⟩ := D.expected (σ:=σ) he Q (fun u ↦ by rw [h1];exact (hu u).1)
    (fun u ↦ by rw [h2];exact (hu u).2.1) (fun u ↦ by rw [h1];exact (hu u).2.2)
  refine ⟨loosen (D.w u),rfl,rfl,?_⟩
  simpa only [show ∀ ω, cost (D.w u) (Q ω) = validCost A (loosen (D.w u)) (P ω)
    from fun ω ↦ congrFun (h2 u) ω] using h
end Sample
end Saddle.Hard
