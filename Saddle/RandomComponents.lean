import Saddle.CoordinateCosts

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}


open Saddle.Hard.Axis
open scoped ENNReal
variable {B : Shape} {A : Params}
variable {Ω : Type} [MeasurableSpace Ω] {σ : Measure Ω} [IsProbabilityMeasure σ]

theorem Distribution.expected_major (D : Distribution d T B ε) (he : 0 < ε) (P : Ω → Tree (V d))
    (e : World d × Ω → ℝ)
    (hu : ∀ u ω, err (D.w u) (D.r u) (P ω) ≤ e (u,ω))
    (hm : ∀ u, Measurable (fun ω ↦ e (u,ω)))
    (hn : ∀ u, Measurable (fun ω ↦ cost (D.w u) (P ω)))
    (hs : ∀ u, Stopping.MeetsOne σ (ε*distance B.params 0 (D.r u))
        (fun ω ↦ e (u,ω))) :
    ∃ u, ENNReal.ofReal (((T:ℝ)+1)/32) < ∫⁻ ω, (cost (D.w u) (P ω) : ℝ≥0∞) ∂σ := by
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
  refine h.trans (measureReal_mono ?_)
  intro u h'
  simp only [Set.mem_ofPred_eq] at h' ⊢
  apply lt_of_lt_of_le h'
  change (if cost (D.w u) (P ω) ≤ T then err (D.w u) (D.r u) (P ω) else _) ≤ _
  simp only [cap,N]
  split <;> first | exact le_rfl | exact hu u ω


def paid (A : Params) (i : Id) (w : Instance (V d) (V d) A) (p : Tree (V d)) :=
  p.count (Instance.oracle A w) i

def UnaryOK (A : Params) (i : Id) (ε : ℝ) (σ : Measure Ω) (P : Ω → Tree (V d)) :=
  ∀ (w : Instance (V d) (V d) A) (r : Pt d), (∀ x y, w.G x y = 0) →
    SaddleAt w.objective r →
      Measurable (fun ω ↦ validError A w r (P ω)) ∧
      Measurable (fun ω ↦ paid A i w (P ω)) ∧
      Stopping.MeetsOne σ (ε * distance A 0 r) (fun ω ↦ validError A w r (P ω))

def UnaryLower (A : Params) (i : Id) (α ε : ℝ) :=
  ∃ (T d : ℕ), √α*(if 4 ≤ α then 2*log (1/ε) else 1) ≤ 512*((T:ℝ)+1) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
      (P : Ω → Tree (V d)), UnaryOK A i ε σ P →
      ∃ w : Instance (V d) (V d) A, (∀ x y, w.G x y = 0) ∧
        ENNReal.ofReal (((T:ℝ)+1)/32) < ∫⁻ ω, (paid A i w (P ω) : ℝ≥0∞) ∂σ

theorem project_expected (P : Ω → Tree (V d)) (D : Distribution d T B ε)
    (he : 0 < ε) (port : Port (V d)) (J : Full (V d) (V d) B → Instance (V d) (V d) A)
    (S : Pt d → Pt d) (hp : UnaryOK A port.i ε σ P)
    (silent : ∀ w x y, (J w).G x y = 0)
    (ho : ∀ w, Instance.oracle A (J w) = port.answer w)
    (hr : ∀ u, SaddleAt (J (D.w u)).objective (S (D.r u)))
    (h0 : ∀ u, distance A 0 (S (D.r u)) = distance B.params 0 (D.r u))
    (hh : ∀ u z, distance B.params (port.pre z) (D.r u) ≤ distance A z (S (D.r u))) :
    ∃ w : Instance (V d) (V d) A, (∀ x y, w.G x y = 0) ∧
      ENNReal.ofReal (((T:ℝ)+1)/32) < ∫⁻ ω, (paid A port.i w (P ω) : ℝ≥0∞) ∂σ := by
  let Q := fun ω ↦ port.route (P ω)
  let e := fun z : World d × Ω ↦ validError A (J (D.w z.1)) (S (D.r z.1)) (P z.2)
  have heq (u ω) : cost (D.w u) (Q ω) = paid A port.i (J (D.w u)) (P ω) := by
    rw [paid,ho];exact (port.equal (D.w u) (P ω)).2
  have hm (u) := hp _ _ (silent _) (hr u)
  have hu (u ω) : err (D.w u) (D.r u) (Q ω) ≤ e (u,ω) := by
    unfold err Q e validError
    rw [(port.equal (D.w u) (P ω)).1,ho]
    exact hh _ _
  obtain ⟨u,h⟩ := D.expected_major (σ:=σ) he Q e hu (fun u ↦ (hm u).1)
    (fun u ↦ by simp only [heq];exact (hm u).2.1)
    (fun u ↦ by rw [← h0];exact (hm u).2.2)
  exact ⟨_,silent (D.w u),by simpa only [heq] using h⟩

theorem random_f (A : Params) (he : 0 < ε) (hu : ε ≤ 1/2) :
    UnaryLower A 0 (A.Lf/A.μx) ε := by
  obtain ⟨T,d,D,hz,hb⟩ := random_first (Xshape A) he hu
  refine ⟨T,d,hb,?_⟩
  intro Ω _ σ _ P hp
  refine project_expected P D he (left A) onlyF id hp (fun _ _ _ ↦ rfl) ?_ ?_ ?_ ?_
  · intro w;funext i z;fin_cases i <;> rfl
  · intro u x y
    let w := D.w u
    let r := D.r u
    have hr : SaddleAt w.F r := (D.saddle u).unique.1
    have h0 : r.snd = 0 := hz u
    have hu := (hr x 0).2
    rw [h0] at hu
    change w.F r.fst 0 + 0 - quad A.μy y ≤ w.F r.fst 0 + 0 - quad A.μy r.snd ∧
      w.F r.fst 0 + 0 - quad A.μy r.snd ≤ w.F x 0 + 0 - quad A.μy r.snd
    rw [h0]
    constructor <;> linarith only [hu,quad_min A.hy y]
  · intro u;rfl
  · intro u z
    let r := D.r u
    have h0 : r.snd = 0 := hz u
    change √(A.μx * ‖z.fst-r.fst‖^2 + A.μy * ‖0-r.snd‖^2) ≤ distance A z r
    unfold distance;rw [h0,sub_self,norm_zero]
    exact sqrt_le_sqrt (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖z.snd-0‖]) A.hy.le))

theorem random_g (A : Params) (he : 0 < ε) (hu : ε ≤ 1/2) :
    UnaryLower A 1 (A.Lg/A.μy) ε := by
  obtain ⟨T,d,D,hz,hb⟩ := random_first (Yshape A) he hu
  refine ⟨T,d,hb,?_⟩
  intro Ω _ σ _ P hp
  refine project_expected P D he (right A) onlyG (fun z ↦ pair 0 z.fst) hp (fun _ _ _ ↦ rfl) ?_ ?_ ?_ ?_
  · intro w;funext i z;fin_cases i <;> rfl
  · intro u x y
    let w := D.w u
    let r := D.r u
    have hr : SaddleAt w.F r := (D.saddle u).unique.1
    have h0 : r.snd = 0 := hz u
    have hu := (hr y 0).2
    rw [h0] at hu
    change quad A.μx (0:V d) + 0 - w.F y 0 ≤ quad A.μx (0:V d)+0-w.F r.fst 0 ∧
      quad A.μx (0:V d)+0-w.F r.fst 0 ≤ quad A.μx x + 0 - w.F r.fst 0
    constructor <;> linarith only [hu,quad_min A.hx x]
  · intro u
    let r := D.r u
    have h0 : r.snd = 0 := hz u
    change √(A.μx * ‖(0:V d)-0‖^2 + A.μy * ‖0-r.fst‖^2) =
      √(A.μy * ‖0-r.fst‖^2 + A.μx * ‖0-r.snd‖^2)
    rw [h0,add_comm]
  · intro u z
    let r := D.r u
    have h0 : r.snd = 0 := hz u
    change √(A.μy * ‖z.snd-r.fst‖^2 + A.μx * ‖0-r.snd‖^2) ≤
        √(A.μx * ‖z.fst-0‖^2 + A.μy * ‖z.snd-r.fst‖^2)
    rw [h0,sub_self,norm_zero,add_comm]
    exact sqrt_le_sqrt (add_le_add (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖z.fst-0‖]) A.hx.le) le_rfl)

end Sample
end Saddle.Hard
