import Saddle

/-! Read this file first. The first two examples expand the upper bounds, the restart
count, the quantifier order, and the accuracy criterion independently of the
intermediate proofs. Neither example has an input describing an execution,
a query tree, a certificate or an inner solver. -/
noncomputable section
namespace Check

open Saddle.Energy Saddle.Oracle Saddle.Budgets Real

variable {X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

def error (μ ν : ℝ) (z r : Pair X Y) :=
  √(μ * ‖z.fst - r.fst‖^2 + ν * ‖z.snd - r.snd‖^2)

def saddle (F : X → Y → ℝ) (r : Pair X Y) :=
  ∀ x y, F r.fst y ≤ F r.fst r.snd ∧ F r.fst r.snd ≤ F x r.snd

def C : ℝ := 13200^4 * (12 * (2 * 79 * 90000 + 1))

/-- Theorem 2.2. The same three counters refer to one and the same run. -/
example (A : Params) (u : Pair X Y) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : Plan (Pair X Y) (Pair X Y), ∀ w : Instance X Y A,
      let F := fun x y ↦ w.f x + w.G x y - w.g y
      let o := Instance.oracle A w
      let k : ℕ := ⌈Real.logb 2 (1/ε)⌉₊
      (∃! r, saddle F r) ∧
      (∀ r, saddle F r → error A.μx A.μy (p.run o) r ≤ ε * error A.μx A.μy u r) ∧
      (p.count o 0 : ℝ) ≤ k * (C * √(A.Lf/A.μx)) ∧
      (p.count o 1 : ℝ) ≤ k * (C * √(A.Lg/A.μy)) ∧
      (p.count o 2 : ℝ) ≤ k * (3 * C *
        (1 + √(max (A.Lxx/A.μx) (A.Lyy/A.μy)) + A.Lxy/√(A.μx*A.μy) +
          √(A.Lxy * √(A.Lxx*A.Lyy) / (A.μx*A.μy)))) := by
  obtain ⟨p,hp⟩ := Instance.simultaneous A hε u
  exact ⟨p,fun w ↦ ⟨w.saddle_exists,hp w⟩⟩

/-- Only the upper bound of Theorem 2.3. All queries are counted. -/
example (B : Shape) (u : Pair X Y) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : Plan (Pair X Y) (Pair X Y), ∀ w : Full X Y B,
      let a := B.Lx/B.μx
      let b := B.Ly/B.μy
      let c := B.Lxy/√(B.μx*B.μy)
      let k : ℕ := ⌈Real.logb 2 (1/ε)⌉₊
      (∃! r, saddle w.F r) ∧
      (∀ r, saddle w.F r →
        error B.μx B.μy (p.run (fun _ ↦ w.reply)) r ≤ ε * error B.μx B.μy u r) ∧
      (p.total w.reply : ℝ) ≤ k * (12 * C * √(a+b+c*√(a*b)+c^2)) := by
  obtain ⟨p,hp⟩ := Full.upper B hε u
  exact ⟨p,fun w ↦ ⟨w.saddle_exists,hp w⟩⟩

#print axioms Instance.simultaneous
#print axioms Instance.halving
#print axioms Full.upper
#print axioms Full.common_bound
#print axioms deterministic_equivalence


namespace Lower
open Saddle.Hard Saddle.Resisting

/-- Fixed cap, value plus both partial gradients. A separate transcript, in
the original units, records the answers of the single fixed objective. -/
def transcript {B : Shape} {d : ℕ} (w : Full (V d) (V d) B)
    (ask : History (V d) → Point (V d)) : ℕ → History (V d)
  | 0 => []
  | t+1 =>
    let l := transcript w ask t
    let q := ask l
    (q,w.F q.fst q.snd,pair (w.gx q.fst q.snd) (w.gy q.fst q.snd)) :: l

theorem same {B : Shape} {d : ℕ} (w : Full (V d) (V d) B)
    (ask : History (V d) → Point (V d)) (t : ℕ) :
    transcript w ask t = observations w ask t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [transcript,observations,ih];rfl

example : ∃ L : ℝ, 0 < L ∧ ∀ (B : Shape) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    let a := B.Lx/B.μx
    let b := B.Ly/B.μy
    let c := B.Lxy/√(B.μx*B.μy)
    ∃ T d : ℕ, √(a+b+c*√(a*b)+c^2) *
      (if 4 ≤ max (max a b) c then 2*log (1/ε) else 1) ≤ L*((T:ℝ)+1) ∧
      ∀ ask out : History (V d) → Point (V d),
        ∃ (w : Full (V d) (V d) B) (r : Point (V d)), saddle w.F r ∧
          ε * error B.μx B.μy 0 r < error B.μx B.μy (out (transcript w ask T)) r := by
  obtain ⟨L,hL,h⟩ := deterministic
  refine ⟨L,hL,?_⟩
  intro B ε he he' a b c
  obtain ⟨T,ht,d,hd⟩ := h B ε he he'
  refine ⟨T,d,ht,?_⟩
  intro ask out
  obtain ⟨w,r,hr,hf⟩ := hd ask out
  refine ⟨w,r,hr.unique.1,?_⟩
  rw [same]
  exact hf

example : ∃ L : ℝ, 0 < L ∧ ∀ (B : Shape) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    let X := B.Lx/B.μx-1
    let Y := B.Ly/B.μy-1
    let c := B.Lxy/√(B.μx*B.μy)
    ∃ d : ℕ, ∀ p : Plan (Point (V d)) (Point (V d)),
    ∃ (w : Full (V d) (V d) B) (r : Point (V d)),
      let o := Instance.oracle B.params w.separate
      saddle w.separate.objective r ∧
      (error B.μx B.μy (p.run o) r ≤ ε * error B.μx B.μy 0 r →
        (1+√(max X Y)+c+√(c*√(X*Y))) *
        (if 4 ≤ max (max (B.Lx/B.μx) (B.Ly/B.μy)) c then 2*log (1/ε) else 1)
        ≤ L * p.count o 2) := coupling_lower

#print axioms nonlinear
#print axioms deterministic
#print axioms lower
#print axioms coupling_lower
#print axioms Sample.on_prefix
#print axioms Sample.chain_family
#print axioms Sample.mean_cost

open MeasureTheory
open scoped ENNReal
open Saddle.Hard.Axis Saddle.Hard.Sample

/-- All three query counts in the notation of the simultaneous upper bound. -/
example (A : Params) : ∃ d : ℕ, Expensive A d 0 √(A.Lf/A.μx) := f_lower A
example (A : Params) : ∃ d : ℕ, Expensive A d 1 √(A.Lg/A.μy) := g_lower A

example : ∃ L : ℝ, 0 < L ∧ ∀ (A : Params) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    ∃ d : ℕ, ∀ p : Plan (Point (V d)) (Point (V d)),
    ∃ (w : Instance (V d) (V d) A) (r : Point (V d)),
      let o := Instance.oracle A w
      let c := A.Lxy/√(A.μx*A.μy)
      let X := A.Lxx/A.μx
      let Y := A.Lyy/A.μy
      w.f = quad A.μx ∧ w.g = quad A.μy ∧ saddle w.objective r ∧
      (error A.μx A.μy (p.run o) r ≤ ε * error A.μx A.μy 0 r →
        (1+√(max X Y)+c+√(A.Lxy*√(A.Lxx*A.Lyy)/(A.μx*A.μy))) *
        (if 4 ≤ max (max (1+X) (1+Y)) c then 2*log (1/ε) else 1) ≤ L*p.count o 2) :=
  G_lower

/-- A success-probability guarantee alone already implies the impossibility.
Measurability is imposed only on costs and errors at each fixed objective. -/
example (K : ℝ) (hK : 0 < K) :
    ∃ (t : ℝ) (d : ℕ), 1 ≤ t ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
      (P : Ω → Plan (Point (V d)) (Point (V d))),
    let A : Params := ⟨1,1,1,1,t^4,t^4,t^2,by norm_num,by norm_num,le_rfl,le_rfl,
      by positivity,by positivity,by positivity⟩
    (∀ (w : Instance (V d) (V d) A) (r : Point (V d)),
      w.f = quad 1 → w.g = quad 1 → saddle w.objective r →
      let o := Instance.oracle A w
      Measurable (fun ω ↦ error 1 1 ((P ω).run o) r) ∧
      Measurable (fun ω ↦ (P ω).count o 2) ∧
      2/3 ≤ σ.real {ω | error 1 1 ((P ω).run o) r ≤ 1/2 * error 1 1 0 r}) →
    ∃ w : Instance (V d) (V d) A, w.f = quad 1 ∧ w.g = quad 1 ∧
      ENNReal.ofReal (K*(1+t^2+t^2)) <
        ∫⁻ ω, ((P ω).count (Instance.oracle A w) 2 : ℝ≥0∞) ∂σ := by
  obtain ⟨t,d,ht,h⟩ := no_root_random K hK
  refine ⟨t,d,ht,?_⟩
  intro Ω _ σ _ P A hp
  apply h Ω σ P
  intro w r hf hg hr
  obtain ⟨h1,h2,h3⟩ := hp w r hf hg hr
  exact ⟨h1,h2,Or.inl h3⟩

#print axioms f_lower
#print axioms g_lower
#print axioms G_lower
#print axioms no_root
#print axioms accumulated
#print axioms built
#print axioms mixed_random
#print axioms no_root_random

/-- These two checks cover c ≤ √(ab), including equality at the diagonal moduli. -/
example : ∃ L : ℝ, 0 < L ∧ ∀ (B : Shape) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    B.Lxy ≤ √(B.Lx * B.Ly) →
    let a := B.Lx/B.μx
    let b := B.Ly/B.μy
    let c := B.Lxy/√(B.μx*B.μy)
    Required B ε (√(a+b+c*√(a*b)+c^2) *
      (if 4 ≤ max (max a b) c then 2*log (1/ε) else 1) / L) := by
  obtain ⟨L,hL,h⟩ := certified
  exact ⟨L,hL,fun B ε he hu hc ↦ h B ε he hu (Or.inl hc)⟩

example : ∃ L : ℝ, 0 < L ∧ ∀ (A : Params) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    A.Lxy ≤ √((A.μx+A.Lxx)*(A.μy+A.Lyy)) →
    let c := A.Lxy/√(A.μx*A.μy)
    let X := A.Lxx/A.μx
    let Y := A.Lyy/A.μy
    RequiredG A ε ((1+√(max X Y)+c+√(A.Lxy*√(A.Lxx*A.Lyy)/(A.μx*A.μy))) *
      (if 4 ≤ max (max (1+X) (1+Y)) c then 2*log (1/ε) else 1) / L) := by
  obtain ⟨L,hL,h⟩ := random_G
  exact ⟨L,hL,fun A ε he hu hc ↦ h A ε he hu (Or.inl hc)⟩

#print axioms random_f
#print axioms random_g
#print axioms random_range
#print axioms certified
#print axioms random_G

/-- Endpoints in the larger model with exact function values, no query radius
bound, and an almost-sure rather than everywhere-finite stopping time. -/
example : ∃ L : ℝ, 0 < L ∧ ∀ (B : Shape) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    (B.μx < B.Lx ∧ B.μy < B.Ly) →
    let a := B.Lx/B.μx
    let b := B.Ly/B.μy
    let c := B.Lxy/√(B.μx*B.μy)
    HistoryPrice B ε (√(a+b+c*√(a*b)+c^2) *
      (if 4 ≤ max (max a b) c then 2*log (1/ε) else 1) / L) := by
  obtain ⟨L,hL,h⟩ := history_full
  exact ⟨L,hL,fun B ε he hu hc ↦ h B ε he hu (Or.inr hc)⟩

example : ∃ L : ℝ, 0 < L ∧ ∀ (A : Params) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    (NonbilinearCoupling A ∨ A.Lxy ≤ √((A.μx+A.Lxx)*(A.μy+A.Lyy))) →
    let c := A.Lxy/√(A.μx*A.μy)
    let X := A.Lxx/A.μx
    let Y := A.Lyy/A.μy
    HistoryPriceG A ε ((1+√(max X Y)+c+√(A.Lxy*√(A.Lxx*A.Lyy)/(A.μx*A.μy))) *
      (if 4 ≤ max (max (1+X) (1+Y)) c then 2*log (1/ε) else 1) / L) := by
  obtain ⟨L,hL,h⟩ := history_G
  refine ⟨L,hL,?_⟩
  intro A ε he hu hh
  exact h A ε he hu (hh.elim (fun h' ↦ Or.inr (nonlinear_positive h'))
    (fun h' ↦ Or.inl (Or.inl h')))

example (K : ℝ) (hK : 0 < K) :
    ∃ (t : ℝ), 1 ≤ t ∧
    let A : Params := ⟨1,1,1,1,t^4,t^4,t^2,by norm_num,by norm_num,le_rfl,le_rfl,
      by positivity,by positivity,by positivity⟩
    ∃ d : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
      (P : Ω → Rules d) (N : Instance (V d) (V d) A → Ω → ℕ),
      (∀ w r, w.f = quad 1 → w.g = quad 1 → saddle w.objective r →
        Succeeds P σ (fun z ↦ (w.G z.fst z.snd,pair (w.gx z.fst z.snd) (w.gy z.fst z.snd)))
          (N w) (fun z ↦ error 1 1 z r) (1/2*error 1 1 0 r)) →
      ∃ w, w.f = quad 1 ∧ w.g = quad 1 ∧
        ENNReal.ofReal (K*(1+t^2+t^2)) < ∫⁻ ω, (N w ω : ℝ≥0∞) ∂σ :=
  no_root_history K hK

#print axioms accumulated_precise
#print axioms precise_restore
#print axioms small_slack
#print axioms interior_law
#print axioms random_full_interior
#print axioms random_G_interior
#print axioms history_full
#print axioms history_G
#print axioms history_f
#print axioms history_g
#print axioms no_root_history
#print axioms nonlinear_positive
#print axioms nonlinear_region
#print axioms one_query
#print axioms HistoryLaw.discrete_mass
#print axioms HistoryLaw.expected

/- Previously abstract existence statements, now individually checked. -/
example : Frame.FrameInput := Rotation.concrete_frames
example : FixedInfo := Rotation.fixed_info
example : FixedBilinear := fixed_bilinear
example : TightCase := tight_case

/- No restriction on the diagonal parameters or the mixed constant. -/
example : ∃ L : ℝ, 0 < L ∧ ∀ (B : Shape) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    let a := B.Lx/B.μx
    let b := B.Ly/B.μy
    let c := B.Lxy/√(B.μx*B.μy)
    let factor := if 4 ≤ max (max a b) c then 2*log (1/ε) else 1
    ∃ d : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
      (P : Ω → Rules d) (N : Full (V d) (V d) B → Ω → ℕ), JointRules P →
      (∀ w r, SaddleAt w.F r → Succeeds P σ (fun z ↦ (w.F z.fst z.snd,w.reply z))
        (N w) (fun z ↦ distance B.params z r) (ε*distance B.params 0 r)) →
      ∃ w, ENNReal.ofReal (√(a+b+c*√(a*b)+c^2)*factor/L) < ∫⁻ ω, (N w ω : ℝ≥0∞) ∂σ :=
  all_history
example : ∃ L : ℝ, 0 < L ∧ ∀ (A : Params) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    let c := A.Lxy/√(A.μx*A.μy)
    let X := A.Lxx/A.μx
    let Y := A.Lyy/A.μy
    let factor := if 4 ≤ max (max (1+X) (1+Y)) c then 2*log (1/ε) else 1
    ∃ d : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
      (P : Ω → Rules d) (N : Instance (V d) (V d) A → Ω → ℕ), JointRules P →
      (∀ w r, w.f = quad A.μx → w.g = quad A.μy → SaddleAt w.objective r →
        Succeeds P σ (fun z ↦ (w.G z.fst z.snd,pair (w.gx z.fst z.snd) (w.gy z.fst z.snd)))
          (N w) (fun z ↦ distance A z r) (ε*distance A 0 r)) →
      ∃ w, w.f = quad A.μx ∧ w.g = quad A.μy ∧
        ENNReal.ofReal ((1+√(max X Y)+c+√(A.Lxy*√(A.Lxx*A.Lyy)/(A.μx*A.μy))) * factor/L) <
          ∫⁻ ω, (N w ω : ℝ≥0∞) ∂σ :=
  all_G

example : ∃ L : ℝ, 0 < L ∧ ∀ (B : Shape) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    let a := B.Lx/B.μx
    let b := B.Ly/B.μy
    let c := B.Lxy/√(B.μx*B.μy)
    let factor := if 4 ≤ max (max a b) c then 2*log (1/ε) else 1
    ∃ d : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
      (P : Ω → Rules d) (N : Full (V d) (V d) B → Ω → ℕ), JointRules P →
      (∀ w r, SmoothPayoff w.F → SaddleAt w.F r → Succeeds P σ (fun z ↦ (w.F z.fst z.snd,w.reply z))
        (N w) (fun z ↦ distance B.params z r) (ε*distance B.params 0 r)) →
      ∃ w, SmoothPayoff w.F ∧ ENNReal.ofReal (√(a+b+c*√(a*b)+c^2)*factor/L) < ∫⁻ ω, (N w ω : ℝ≥0∞) ∂σ :=
  smooth_full
example : ∃ L : ℝ, 0 < L ∧ ∀ (A : Params) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    let c := A.Lxy/√(A.μx*A.μy)
    let X := A.Lxx/A.μx
    let Y := A.Lyy/A.μy
    let factor := if 4 ≤ max (max (1+X) (1+Y)) c then 2*log (1/ε) else 1
    ∃ d : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
      (P : Ω → Rules d) (N : Instance (V d) (V d) A → Ω → ℕ), JointRules P →
      (∀ w r, w.f = quad A.μx → w.g = quad A.μy → SmoothPayoff w.G → SaddleAt w.objective r →
        Succeeds P σ (fun z ↦ (w.G z.fst z.snd,pair (w.gx z.fst z.snd) (w.gy z.fst z.snd)))
          (N w) (fun z ↦ distance A z r) (ε*distance A 0 r)) →
      ∃ w, w.f = quad A.μx ∧ w.g = quad A.μy ∧ SmoothPayoff w.G ∧
        ENNReal.ofReal ((1+√(max X Y)+c+√(A.Lxy*√(A.Lxx*A.Lyy)/(A.μx*A.μy))) * factor/L) <
          ∫⁻ ω, (N w ω : ℝ≥0∞) ∂σ :=
  smooth_G

#print JointRules
#print Succeeds

#print Saddle.Stopping.MeetsOne
#print SmoothPayoff
#check full_random_bound
#check G_random_bound
#check sharp_full
#check sharp_G
#print axioms Frame.projection
#print axioms Frame.Copies.small
#print axioms Frame.miss
#print axioms Frame.SystemData.law
#print axioms Rotation.preserve_forward
#print axioms Rotation.preserve_backward
#print axioms Rotation.Ready.attach
#print axioms Rotation.swap_invariant
#print axioms Rotation.State.probe
#print axioms Rotation.State.new_copies
#print axioms Rotation.State.two
#print axioms Rotation.rounds
#print axioms Rotation.read_state
#print axioms Rotation.predict_meas
#print axioms Rotation.read_visible
#print axioms Rotation.coupling_norm
#print axioms Rotation.stationary
#print axioms Rotation.saddleR
#print axioms Rotation.info_meas
#print axioms Rotation.metricR
#print axioms Rotation.stepR
#check Rotation.tridiagonal_tail
#print axioms Rotation.band_step
#print axioms Rotation.tridiagonal_tail
#print axioms Rotation.concrete_frames
#print axioms Rotation.fixed_info
#print axioms fixed_bilinear
#print axioms tight_case
#print axioms all_history
#print axioms all_G
#print axioms gradient_all
#print axioms gradient_G
#print axioms full_random_bound
#print axioms G_random_bound
#print axioms smooth_f
#print axioms smooth_g
#print axioms smooth_full
#print axioms smooth_G
#print axioms common_lower
#print axioms sharp_full
#print axioms sharp_G
#print axioms restart_rate
#print axioms restart_compare
end Lower
end Check

namespace Check.V5
open Filter
open Saddle.Energy Saddle.Oracle Saddle.Budgets Real MeasureTheory
open Saddle.Hard Saddle.Hard.Sample Saddle.Hard.Axis Saddle.Resisting
open Saddle
open scoped ENNReal ContDiff

variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]


/-- Lemma 3.1, including the case L = μ. -/
example {f : X → ℝ} {g : X → X} {μ L : ℝ} (hl : μ ≤ L)
    (hg : ∀ x, HasGradientAt f (g x) x)
    (hc : StrongConvexOn Set.univ μ f)
    (hs : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) :
    ConvexOn ℝ Set.univ (fun x ↦ f x - quad μ x) ∧
    (∀ x, HasGradientAt (fun z ↦ f z - quad μ z) (g x - μ • x) x) ∧
    ∀ x y, ‖(g x - μ • x) - (g y - μ • y)‖ ≤ (L-μ)*‖x-y‖ := by
  refine ⟨strongConvexOn_iff_convex.mp hc,?_,remove_lip (first_order hg hc hs) hl⟩
  intro x
  simpa only [add_zero] using remove_grad (hg x) μ 0

/-- Joint C¹ is obtained from the separate first-order data. -/
example (A : Params) (w : Instance X Y A) :
    ContDiff ℝ 1 w.f ∧ ContDiff ℝ 1 w.g ∧ ContDiff ℝ 1 (fun z : X × Y ↦ w.G z.1 z.2) :=
  ⟨function_C1 w.grad_f w.lip_f,function_C1 w.grad_g w.lip_g,w.joint_C1⟩

example (B : Shape) (w : Full X Y B) :
    ContDiff ℝ 1 (fun z : X × Y ↦ w.F z.1 z.2) := w.joint_C1

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

/-- The measured quadruple consists of stop, label, query and output. -/
def Measured (p : Plan (Pair X Y) (Pair X Y)) :=
  let _ : MeasurableSpace (Pair X Y) := borel (Pair X Y)
  ∀ (Ω : Type) [MeasurableSpace Ω] (t : ℕ),
    Measurable (fun z : Ω × (Fin t → Oracle.Id × Pair X Y × ℝ × Pair X Y) ↦
      Trace.Finite.action (Trace.Finite.read t p (fun i ↦ (z.2 i).2.2.2)))

/-- The same plan for all objectives and all seed distributions. -/
example (A : Params) (u : Pair X Y) (ε : ℝ) (he : 0 < ε) :
    ∃ p : Plan (Pair X Y) (Pair X Y), Measured p ∧ ∀ w : Instance X Y A,
      let o := Instance.oracle A w
      let k : ℕ := ⌈Real.logb 2 (1/ε)⌉₊
      (∀ r, saddle (fun x y ↦ w.f x + w.G x y - w.g y) r →
        error A.μx A.μy (p.run o) r ≤ ε * error A.μx A.μy u r) ∧
      (p.count o 0 : ℝ) ≤ k * (C * √(A.Lf/A.μx)) ∧
      (p.count o 1 : ℝ) ≤ k * (C * √(A.Lg/A.μy)) ∧
      (p.count o 2 : ℝ) ≤ k * (3*C*(1+√(max (A.Lxx/A.μx) (A.Lyy/A.μy)) +
        A.Lxy/√(A.μx*A.μy)+√(A.Lxy*√(A.Lxx*A.Lyy)/(A.μx*A.μy)))) := by
  obtain ⟨p,hp,h⟩ := Trace.Finite.separate A he u
  exact ⟨p,hp.1,h⟩

example (B : Shape) (u : Pair X Y) (ε : ℝ) (he : 0 < ε) :
    ∃ p : Plan (Pair X Y) (Pair X Y), Measured p ∧ ∀ w : Full X Y B,
      let a := B.Lx/B.μx
      let b := B.Ly/B.μy
      let c := B.Lxy/√(B.μx*B.μy)
      let k : ℕ := ⌈Real.logb 2 (1/ε)⌉₊
      (∀ r, saddle w.F r → error B.μx B.μy (p.run (fun _ ↦ w.reply)) r ≤
        ε * error B.μx B.μy u r) ∧
      (p.total w.reply : ℝ) ≤ k * (12*C*√(a+b+c*√(a*b)+c^2)) := by
  obtain ⟨p,hp,h⟩ := Trace.Finite.full B he u
  exact ⟨p,hp.1,h⟩

example (A : Params) (u : Pair X Y) (ε : ℝ) (he : 0 < ε) :
    ∃ p : Plan (Pair X Y) (Pair X Y), Measured p ∧ ∀ w : Instance X Y A,
      w.f = quad A.μx → w.g = quad A.μy →
      let o := fun z : Pair X Y ↦ pair (w.gx z.fst z.snd) (w.gy z.fst z.snd)
      let k : ℕ := ⌈Real.logb 2 (1/ε)⌉₊
      (∀ r, saddle w.objective r → error A.μx A.μy (p.run (fun _ ↦ o)) r ≤
        ε * error A.μx A.μy u r) ∧
      (p.total o : ℝ) ≤ k * (3*C*(1+√(max (A.Lxx/A.μx) (A.Lyy/A.μy)) +
        A.Lxy/√(A.μx*A.μy)+√(A.Lxy*√(A.Lxx*A.Lyy)/(A.μx*A.μy)))) := by
  obtain ⟨p,hp,h⟩ := Trace.Finite.coupling A he u
  exact ⟨p,hp.1,h⟩

/-- Only one call in the exception to the uniform logarithmic lower bound. -/
example (B : Shape) (hx : B.Lx = B.μx) (hy : B.Ly = B.μy) (hc : B.Lxy = 0) :
    ∃ p : Plan (Pair X Y) (Pair X Y), Measured p ∧ ∀ w : Full X Y B,
      p.total w.reply = 1 ∧ saddle w.F (p.run (fun _ ↦ w.reply)) := by
  obtain ⟨p,hp,h⟩ := Trace.Finite.one_call (X := X) (Y := Y) B hx hy hc
  exact ⟨p,hp.1,h⟩

example (B : Shape) (L : ℝ) (hx : B.Lx ≤ L) (hy : B.Ly ≤ L)
    (hc : B.Lxy ≤ L) (u : Pair X Y) :
    ∃ p : Plan (Pair X Y) (Pair X Y), Measured p ∧ ∀ w : Full X Y B,
      (∀ r, saddle w.F r → error B.μx B.μy (p.run (fun _ ↦ w.reply)) r ≤
        1/2 * error B.μx B.μy u r) ∧
      (p.total w.reply : ℝ) ≤ (24*√2*C)*L/√(B.μx*B.μy) := by
  obtain ⟨p,hp,h⟩ := Trace.Finite.common B hx hy hc u
  exact ⟨p,hp.1,h⟩

/-- Actual cost from the first stopping time. No input counter or output function. -/
example : ∃ K : ℝ, 0 < K ∧ ∀ (A : Params) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    let a := A.Lxx/A.μx
    let b := A.Lyy/A.μy
    let c := A.Lxy/√(A.μx*A.μy)
    let k : ℕ := ⌈Real.logb 2 (1/ε)⌉₊
    (ε = 1/2 ∨ 4 ≤ max (max (1+a) (1+b)) c) →
    ∃ d : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
      (P : Multi.Method Ω d),
      (∀ (w : Instance (V d) (V d) A) r,
        (w.f = quad A.μx ∧ w.g = quad A.μy ∧ SmoothPayoff w.G) →
        saddle w.objective r →
        (∀ᵐ (u : Ω) ∂σ, ∃ t, Multi.stopsAt P (Multi.info w) (Multi.start u) t) ∧
        Saddle.Stopping.MeetsOne σ (ε*error A.μx A.μy 0 r)
          (fun u ↦ error A.μx A.μy (Multi.answerAt P (Multi.info w) u) r)) →
      ∃ w : Instance (V d) (V d) A,
        (w.f = quad A.μx ∧ w.g = quad A.μy ∧ SmoothPayoff w.G) ∧
        ENNReal.ofReal (k * (1+√(max a b)+c+√(A.Lxy*√(A.Lxx*A.Lyy)/(A.μx*A.μy)))/K) <
        ∫⁻ u, (Multi.callsAt P (Multi.info w) 2 u : ℝ≥0∞) ∂σ :=
  Multi.price_G

example (A : Params) : Multi.Price A 0 (1/2) (√(A.Lf/A.μx)/16384)
    (fun w ↦ (∀ x y, w.G x y = 0) ∧ w.g = quad A.μy ∧ InfDiff w.f) := Multi.price_f A

example (A : Params) : Multi.Price A 1 (1/2) (√(A.Lg/A.μy)/16384)
    (fun w ↦ (∀ x y, w.G x y = 0) ∧ w.f = quad A.μx ∧ InfDiff w.g) := Multi.price_g A

/-- Revised Theorem 2.3(b), with arbitrary relative accuracy and a threshold for f only.
The cost counts calls to f in the actual adaptive, three-oracle execution. -/
example (A : Params) (ε : ℝ) (he : 0 < ε) (hu : ε ≤ 1 / 2) :
    let κ := A.Lf / A.μx
    let b := √κ * (if 4 ≤ κ then 2 * log (1 / ε) else 1) / 16384
    Multi.Price A 0 ε b
      (fun w ↦ (∀ x y, w.G x y = 0) ∧ w.g = quad A.μy ∧ ContDiff ℝ ∞ w.f) ∧
    Multi.PurePrice A 0 ε b
      (fun w ↦ (∀ x y, w.G x y = 0) ∧ w.g = quad A.μy ∧ ContDiff ℝ ∞ w.f) :=
  ⟨Multi.price_f_rate A ε he hu, Multi.pure_f_rate A ε he hu⟩

/-- The threshold for g is independent of the condition number of f. -/
example (A : Params) (ε : ℝ) (he : 0 < ε) (hu : ε ≤ 1 / 2) :
    let κ := A.Lg / A.μy
    let b := √κ * (if 4 ≤ κ then 2 * log (1 / ε) else 1) / 16384
    Multi.Price A 1 ε b
      (fun w ↦ (∀ x y, w.G x y = 0) ∧ w.f = quad A.μx ∧ ContDiff ℝ ∞ w.g) ∧
    Multi.PurePrice A 1 ε b
      (fun w ↦ (∀ x y, w.G x y = 0) ∧ w.f = quad A.μx ∧ ContDiff ℝ ∞ w.g) :=
  ⟨Multi.price_g_rate A ε he hu, Multi.pure_g_rate A ε he hu⟩

example (L : ℝ) (hL : 0 < L) :
    ∃ t : ℝ, 1 ≤ t ∧ Multi.Price (testFamily t) 2 (1/2) (L*(1+t^2+t^2))
      (fun w ↦ w.f = quad 1 ∧ w.g = quad 1 ∧ SmoothPayoff w.G) :=
  Trace.Finite.no_root L hL


/-- Paper quantifiers for the randomized lower bound for the full objective.
The dimension is fixed before the method, the hard instance before the seed. -/
example : ∃ K : ℝ, 0 < K ∧ ∀ (B : Shape) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    let a := B.Lx/B.μx
    let b := B.Ly/B.μy
    let c := B.Lxy/√(B.μx*B.μy)
    let k : ℕ := ⌈Real.logb 2 (1/ε)⌉₊
    (ε = 1/2 ∨ 4 ≤ max (max a b) c) →
    ∃ d : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
      (P : Ω → Rules d), FiniteHistory P →
      (∀ (w : Full (V d) (V d) B) (r : Pt d), SmoothPayoff w.F → saddle w.F r →
        (∀ᵐ u ∂σ, ∃ t, (P u).stops (fullInfo w) t) ∧
        Saddle.Stopping.MeetsOne σ (ε*error B.μx B.μy 0 r) (fun u ↦
          error B.μx B.μy ((P u).out ((P u).logbook (fullInfo w)
            ((P u).index (fullInfo w)))) r)) →
      ∃ w : Full (V d) (V d) B, SmoothPayoff w.F ∧
        ENNReal.ofReal (k * √(a+b+c*√(a*b)+c^2)/K) <
        ∫⁻ u, ((P u).index (fullInfo w) : ℝ≥0∞) ∂σ := by
  obtain ⟨K,hK,h⟩ := paper_full
  exact ⟨K,hK,fun B ε he hu hx ↦ (h B ε he hu hx).1⟩


/-- Proposition 3.2 before minimization over the weights. This does not assume
a rank, a solution procedure, a residual certificate or an execution trace. -/
example {U Ω S : Type} [TopologicalSpace U] [TopologicalSpace S] [Nonempty S]
    {O : System Ω U} {K D R : Bill} {P Q M N c s t : ℝ}
    {G : Link O X Y M N c R} {p : S → Term O X P K} {q : S → Term O Y Q D}
    (hG : Trace.Linked G) (hp : Trace.Reads p) (hq : Trace.Reads q)
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hst : s*t = max 1 c) :
    Trace.Halves O
      (Oracle.scale (C*√(1+P)) K + Oracle.scale (C*√(1+Q)) D +
        Oracle.scale (C*(s*t+t*√M+s*√N)) R) (fun v ↦ G.field (p v) (q v)) :=
  Trace.solve_all O 4 hG hp hq hs ht hst (a := true) (b := true)
    (by simp [Valid]) (by simp [Valid]) (rank_le_four _ _ _ _)

/-- The contraction holds at each permissible k, including the first admissible integer. -/
example {F : Problem X Y} {n : ℝ} (hn : 1 ≤ n) {k : ℕ} (z : ℕ → State X Y)
    (h : Run F (64*n^2) z k) (hu : (z 0).u = (z 0).b) (hv : (z 0).v = (z 0).y)
    (hk : 4*√(64*n^2) ≤ (k : ℝ)) :
    √(‖(z k).b - F.xs‖^2 + ‖(z k).y - F.ys‖^2) ≤
      √(‖(z 0).b - F.xs‖^2 + ‖(z 0).y - F.ys‖^2)/2 :=
  h.contraction (by have hpos : 0 < n := by linarith
                    positivity) hu hv hk

#print Trace.Reads
#print Trace.Linked
#print Trace.Rel
#print Trace.Stages
#print Saddle.Energy.Run
#print Saddle.Energy.Step
#print Saddle.Energy.Residual
#print Saddle.Oracle.Valid
#print Saddle.Oracle.Params
#print Saddle.Oracle.Shape
#print Saddle.Oracle.Instance.oracle
#print Saddle.Oracle.Full.reply
#print Saddle.Oracle.Trace.Finite.rule
#print Saddle.Oracle.Trace.Finite.action
#print Saddle.Oracle.Trace.Finite.read
#print Saddle.Oracle.Trace.Finite.log
#print Multi.time
#print Multi.answerAt
#print Multi.callsAt
#print testFamily
open scoped Topology
/-- The absolute constant precedes all chain parameters. Neither radius
nor either cutoff is allowed to depend on a target space or embedding. -/
example : ∃ C : ℝ, ∃ hc : Bounds C,
    ∀ (r N : ℕ) (n θ : ℝ) (hr : 2 ≤ r) (hn : 16 ≤ n), 1 ≤ θ → θ ≤ n →
    let D : Design := ⟨r,N,n,C,hr,hn,hc⟩
    ∃ (η R : ℝ) (f : Pt (D.size+1) → ℝ) (ξ : ℝ → ℝ) (B : Shape),
      0 < η ∧ 0 < R ∧ ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ ξ ∧
      (∀ t, R ≤ t → ξ t = 0) ∧ (∀ t, |t| ≤ ‖center D‖ → ξ t = 1) ∧
      (∀ k < D.size, ∀ z, ‖z - Sample.cut k z‖ < η → f =ᶠ[𝓝 z] f ∘ Sample.cut (k+1)) ∧
      B.μx = 1 ∧ B.μy = 1 ∧ B.Lx = 3*D.diag θ 1 ∧ B.Ly = 3*D.diag 1 θ ∧
      B.Lxy = 3*D.mix ∧
      ∀ (X₁ Y₁ : Type) [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
        [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁] [CompleteSpace Y₁]
        [FiniteDimensional ℝ X₁] [FiniteDimensional ℝ Y₁]
        (U : V (D.size+1) →ₗᵢ[ℝ] X₁) (W : V (D.size+1) →ₗᵢ[ℝ] Y₁),
        ∃ w : Full X₁ Y₁ B, w.F = localFormula ξ f U W ∧
          ContDiff ℝ ∞ (fun z : X₁ × Y₁ ↦ w.F z.1 z.2) ∧
          StrictAt B.params w.F (planted U W (center D)) := by
  obtain ⟨C,hc⟩ := exists_bounds
  refine ⟨C,hc,?_⟩
  intro r N n θ hr hn hθ hu D
  apply paper_cut D hθ (le_refl 1)
  · change 1 ≤ n*θ/1
    rw [div_one]
    exact one_le_mul_of_one_le_of_one_le (by linarith) hθ
  · change 1 ≤ n*1/θ
    rw [mul_one]
    exact (one_le_div (by linarith : 0 < θ)).mpr hu


section LayerTest
open Saddle.Hard.Rotation Saddle.Hard.Sample.Frame
local instance layerMs (n : ℕ) : MeasurableSpace (Pt n) := borel (Pt n)
local instance layerBs (n : ℕ) : BorelSpace (Pt n) := ⟨rfl⟩
/-- Lemma 9.3, indexing the layers by 0,...,M and observing the output at the first stop. -/
example {M : ℕ} {B : Shape} {w : Full (V (M+1)) (V (M+1)) B}
    {H : Band (M+1)} (h : Layered w H) {p : Pt (M+1)} (hs : saddle w.F p) (T : ℕ) :
    ∃ (n : ℕ) (e : V n), ‖e‖ = 1 ∧
      (∀ x : GroupR (M+1) n, saddle (bandTask h.controls e x).F (pole e x p.fst p.snd) ∧
        ‖pole e x p.fst p.snd‖ = ‖p‖) ∧
      ∀ q : Rules ((M+1)*n), FiniteHistory (fun _ : Unit ↦ q) →
      let o := fun x ↦ fullInfo (bandTask h.controls e x)
      (∀ x, ∃ t ≤ T, q.stops (o x) t) →
      let z := fun x ↦ q.out (q.logbook (o x) (q.index (o x)))
      let E := {x | 99/100 * (massFrom T p.fst + massFrom T p.snd) ≤
          ‖z x - pole e x p.fst p.snd‖^2}
      MeasurableSet E ∧ 99/100 ≤ (haar (GroupR (M+1) n)).real E :=
  layered_tail h hs T
end LayerTest

#print Saddle.Hard.Sample.cut
#print Saddle.Hard.Sample.projected
#print Saddle.Oracle.StrictAt
#print Saddle.Hard.Rotation.layerMap
#print Saddle.Hard.Rotation.massFrom
#print Saddle.Hard.Design.diag
#print Saddle.Hard.Design.mix
#check Saddle.Hard.exists_bounds
#print Saddle.Oracle.Instance
#print Saddle.Oracle.Full
#print PaperCostFull
#print PaperCostG
#print Saddle.Hard.Rotation.Band
#print Saddle.Hard.Design
#check first_order
#check remove_grad
#check remove_lip
#check Instance.saddle_exists
#check Full.saddle_exists
#check Saddle.Resisting.weighted_resisting_oracle
#check Saddle.Chain.coupling_near_diagonal
#check Saddle.Energy.Run.contraction
#check Saddle.Energy.contraction_at_ceil
#print Trace.Regular
#print Trace.Finite.Jointly
#print Trace.Finite.Implements
#print FiniteHistory
#print Multi.Method
#print Criterion
#print Multi.Price
#print Attains
#print AllThree
#print Rotation.Layered
#print localFormula
#check Trace.Finite.separate
#print axioms Trace.Finite.separate
#check Trace.Finite.full
#print axioms Trace.Finite.full
#check Trace.Finite.coupling
#print axioms Trace.Finite.coupling
#check Trace.Finite.common
#print axioms Trace.Finite.common
#check Trace.Finite.common_price
#print axioms Trace.Finite.common_price
#check Trace.Finite.no_root
#print axioms Trace.Finite.no_root
#check Trace.Finite.one_call
#print axioms Trace.Finite.one_call
#check Trace.Finite.same_coupling
#print axioms Trace.Finite.same_coupling
#check Trace.Finite.same_full
#print axioms Trace.Finite.same_full
#check Trace.Finite.join_cost
#print axioms Trace.Finite.join_cost
#check Trace.Finite.split_cost
#print axioms Trace.Finite.split_cost
#check Trace.Finite.join_regular
#print axioms Trace.Finite.join_regular
#check Trace.Finite.split_regular
#print axioms Trace.Finite.split_regular
#check Trace.Finite.measurable_policy
#print axioms Trace.Finite.measurable_policy
#check Trace.Finite.implements
#print axioms Trace.Finite.implements
#check Trace.Finite.each_read
#print axioms Trace.Finite.each_read
#check Trace.Finite.end_read
#print axioms Trace.Finite.end_read
#check Trace.solve_all
#print axioms Trace.solve_all
#check Trace.Linked.outer_step
#print axioms Trace.Linked.outer_step
#check Trace.Linked.inner
#print axioms Trace.Linked.inner
#check Trace.relative_budget
#print axioms Trace.relative_budget
#check Trace.Reads.two
#print axioms Trace.Reads.two
#check Trace.Linked.small
#print axioms Trace.Linked.small
#check Instance.joint_C1
#print axioms Instance.joint_C1
#check Full.joint_C1
#print axioms Full.joint_C1
#check function_C1
#print axioms function_C1
#check joint_iff_finite
#print axioms joint_iff_finite
#check JointRules.index
#print axioms JointRules.index
#check JointRules.stopped
#print axioms JointRules.stopped
#check criterion_iff
#print axioms criterion_iff
#check cap_implies_expected
#print axioms cap_implies_expected
#check paper_full
#print axioms paper_full
#check paper_G
#print axioms paper_G
#check paper_f
#print axioms paper_f
#check paper_g
#print axioms paper_g
#check Multi.paper_separate
#print axioms Multi.paper_separate
#check Multi.first_separate
#print axioms Multi.first_separate
#check Multi.actual
#print axioms Multi.actual
#check Multi.data_meas
#print axioms Multi.data_meas
#check Multi.single_joint
#print axioms Multi.single_joint
#check Multi.simulation
#print axioms Multi.simulation
#check Multi.price_G
#print axioms Multi.price_G
#check Multi.price_f
#print axioms Multi.price_f
#check Multi.price_g
#print axioms Multi.price_g
#print Multi.Pure
#print Multi.Pure.Run
#print Multi.PurePrice
#print Multi.objectiveRate
#check Multi.objectiveRate_base
#check Multi.objectiveRate_log
#check Multi.price_f_rate
#print axioms Multi.price_f_rate
#check Multi.price_g_rate
#print axioms Multi.price_g_rate
#check Multi.pure_f_rate
#print axioms Multi.pure_f_rate
#check Multi.pure_g_rate
#print axioms Multi.pure_g_rate
#check paper_cut
#print axioms paper_cut
#check arbitrary_embedding
#print axioms arbitrary_embedding
#check Sample.align
#print axioms Sample.align
#check Resisting.align
#print axioms Resisting.align
#check subFull
#print axioms subFull
#check Rotation.paper_band
#print axioms Rotation.paper_band
#check Rotation.Layered.controls
#print axioms Rotation.Layered.controls
#check Rotation.Layered.center
#print axioms Rotation.Layered.center
#check Rotation.layered_tail_at
#print axioms Rotation.layered_tail_at
#check Rotation.layered_tail
#print axioms Rotation.layered_tail
#print Trace.Solves
#print Trace.Halves
#print Trace.Gets
#print Saddle.Budgets.H₀
#print Saddle.Budgets.H₁
#print Saddle.Budgets.H₂
#print Saddle.Budgets.factor
#print Saddle.Resisting.Prefixes
#print Saddle.Resisting.Chain
#print LocalBlock.ray
#print LocalBlock.field
#print LocalBlock.G
#print LocalBlock.potential
#print Multi.Partial.channel
#print Multi.Partial.project
#print Trace.Finite.part
#check Trace.Linked.uniform
#print axioms Trace.Linked.uniform
#check Trace.Linked.level
#print axioms Trace.Linked.level
#check Trace.certify
#print axioms Trace.certify
#check Trace.Reads.halve
#print axioms Trace.Reads.halve
#check Trace.Reads.relative_pair
#print axioms Trace.Reads.relative_pair
#check Trace.Reads.relative_one
#print axioms Trace.Reads.relative_one
#check Trace.Reads.relative_two
#print axioms Trace.Reads.relative_two
#check Saddle.Residual.relative
#print axioms Saddle.Residual.relative
#check Saddle.Budgets.rank_le_four
#print axioms Saddle.Budgets.rank_le_four
#check Saddle.Energy.base_contraction
#print axioms Saddle.Energy.base_contraction
#check Saddle.Resisting.coordinate_lower_bound
#print axioms Saddle.Resisting.coordinate_lower_bound
#check paper_hidden
#print axioms paper_hidden
#check LocalBlock.paper_local
#print axioms LocalBlock.paper_local
#check paper_chain
#print axioms paper_chain
#check Multi.Partial.simulations
#print axioms Multi.Partial.simulations
#check Multi.Partial.one_for_one
#print axioms Multi.Partial.one_for_one
#check Multi.Partial.two_for_one
#print axioms Multi.Partial.two_for_one
#check paper_partial
#print axioms paper_partial
end Check.V5

-- The uniform-budget formulation of the minimax bounds and the examples in Sections 1–2.
#print Saddle.PaperCheck.BudgetsOK
#print Saddle.PaperCheck.minimax
#check Saddle.PaperCheck.sharp
#print axioms Saddle.PaperCheck.sharp
#check Saddle.PaperCheck.restarts_both
#print axioms Saddle.PaperCheck.restarts_both
#check Saddle.PaperCheck.restarts_half
#print axioms Saddle.PaperCheck.restarts_half

-- Table 1 and equation (2.3). Keep the sum for the exact ratio in Section 2.
#print Saddle.PaperCheck.maxForm
#print Saddle.PaperCheck.rescaled
#check Saddle.PaperCheck.block_identity
#print axioms Saddle.PaperCheck.block_identity
#check Saddle.PaperCheck.max_compare
#print axioms Saddle.PaperCheck.max_compare
#check Saddle.PaperCheck.sharp_max
#print axioms Saddle.PaperCheck.sharp_max

#check Saddle.PaperCheck.mixed_window
#print axioms Saddle.PaperCheck.mixed_window
#check Saddle.PaperCheck.ratio_peak
#print axioms Saddle.PaperCheck.ratio_peak
#check Saddle.PaperCheck.intro_price
#print axioms Saddle.PaperCheck.intro_price
#check Saddle.PaperCheck.intro_no_root
#print axioms Saddle.PaperCheck.intro_no_root
#check Saddle.PaperCheck.uneven
#print axioms Saddle.PaperCheck.uneven

-- Corollary 9.4. The known Euclidean radius precedes the method.
#print Saddle.Hard.Sample.RadiusLaw
#print Saddle.Hard.Sample.AbsolutePrice
#check Saddle.Hard.Sample.wl_rate
#print axioms Saddle.Hard.Sample.wl_rate
#check Saddle.Hard.Sample.Dilation.resize
#print axioms Saddle.Hard.Sample.Dilation.resize
#check Saddle.PaperCheck.wang_li_lower
#print axioms Saddle.PaperCheck.wang_li_lower

-- Section 5 and Appendix D of the revised paper
#check Saddle.Holder.Raw.original_exists
#print axioms Saddle.Holder.Raw.original_exists
#check Saddle.Holder.scalar_threshold
#print axioms Saddle.Holder.scalar_threshold
#check Saddle.Holder.Data.stage
#print axioms Saddle.Holder.Data.stage
#check Saddle.Noisy.Draws.of_fresh
#print axioms Saddle.Noisy.Draws.of_fresh
#check Saddle.Noisy.Run.contraction
#print axioms Saddle.Noisy.Run.contraction
#check Saddle.Stochastic.solver
#print axioms Saddle.Stochastic.solver
#check Saddle.Stochastic.theorem54
#print axioms Saddle.Stochastic.theorem54
#check Saddle.Holder.theorem54_original
#print axioms Saddle.Holder.theorem54_original
#check Saddle.Stochastic.smooth_separation
#print axioms Saddle.Stochastic.smooth_separation
#check Saddle.Stochastic.holder_growth
#print axioms Saddle.Stochastic.holder_growth
#check Saddle.Stochastic.Sliding.geometric_bound
#print axioms Saddle.Stochastic.Sliding.geometric_bound
#check Saddle.Stochastic.Sliding.Run.rate
#print axioms Saddle.Stochastic.Sliding.Run.rate
#check Saddle.Stochastic.Sliding.arranged_series
#print axioms Saddle.Stochastic.Sliding.arranged_series
#check Saddle.Stochastic.Sliding.proposition52
#print axioms Saddle.Stochastic.Sliding.proposition52
#check Saddle.Variance.Method.actual_D1
#print axioms Saddle.Variance.Method.actual_D1
#check Saddle.Hard.Sample.Multi.table_G
#print axioms Saddle.Hard.Sample.Multi.table_G
#check Saddle.Hard.Sample.Multi.squared_f
#print axioms Saddle.Hard.Sample.Multi.squared_f
#check Saddle.Hard.Sample.Multi.squared_g
#print axioms Saddle.Hard.Sample.Multi.squared_g
#check Saddle.Holder.Data.diameter
#print axioms Saddle.Holder.Data.diameter
#check Saddle.Noisy.Fresh.batch
#print axioms Saddle.Noisy.Fresh.batch
#check Saddle.Noisy.Fresh.observed
#print axioms Saddle.Noisy.Fresh.observed
#check Saddle.Holder.theorem54_fresh
#print axioms Saddle.Holder.theorem54_fresh
#check Saddle.Stochastic.Sliding.billed
#print axioms Saddle.Stochastic.Sliding.billed
#check Saddle.Stochastic.Sliding.proposition52_fresh
#print axioms Saddle.Stochastic.Sliding.proposition52_fresh
#check Saddle.Hard.Sample.Multi.squared_G
#print axioms Saddle.Hard.Sample.Multi.squared_G
#check Saddle.Hard.Sample.Multi.remainder_pair
#print axioms Saddle.Hard.Sample.Multi.remainder_pair
#check Saddle.Variance.Method.saddle_D1
#print axioms Saddle.Variance.Method.saddle_D1
#check Saddle.Stochastic.balanced_example
#print axioms Saddle.Stochastic.balanced_example
#check Saddle.Stochastic.residual_unbounded
#print axioms Saddle.Stochastic.residual_unbounded
#check Saddle.Stochastic.Sliding.smooth_order
#print axioms Saddle.Stochastic.Sliding.smooth_order
#check Saddle.Variance.Method.actual_lower
#print axioms Saddle.Variance.Method.actual_lower
#check Saddle.Hard.Sample.Multi.objective_budget
#print axioms Saddle.Hard.Sample.Multi.objective_budget
#check Saddle.Stochastic.Sliding.metered52
#print axioms Saddle.Stochastic.Sliding.metered52
#check Saddle.Stochastic.Sliding.blocks_distinct
#print axioms Saddle.Stochastic.Sliding.blocks_distinct
#check Saddle.Stochastic.Sliding.table_at
#print axioms Saddle.Stochastic.Sliding.table_at
#check Saddle.Noisy.Run.asymmetric
#print axioms Saddle.Noisy.Run.asymmetric
#check Saddle.Holder.Data.affine
#print axioms Saddle.Holder.Data.affine
#check Saddle.Variance.gaussian_moments
#print axioms Saddle.Variance.gaussian_moments
#check Saddle.Variance.affine_data
#print axioms Saddle.Variance.affine_data
#check Saddle.Holder.forward_contraction
#print axioms Saddle.Holder.forward_contraction
#check Saddle.Stochastic.Sliding.slide_rate
#print axioms Saddle.Stochastic.Sliding.slide_rate
