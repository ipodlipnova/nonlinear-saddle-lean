import Saddle.RandomRange
import Saddle.Impossible

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}


open Saddle.Hard.Axis
open scoped ENNReal
def ReliableFull {Ω : Type} [MeasurableSpace Ω] (B : Shape) (ε : ℝ)
    (σ : Measure Ω) (P : Ω → Tree (V d)) :=
  ∀ (w : Full (V d) (V d) B) (r : Pt d), SaddleAt w.F r →
    Measurable (fun ω ↦ err w r (P ω)) ∧ Measurable (fun ω ↦ cost w (P ω)) ∧
    Stopping.MeetsOne σ (ε*distance B.params 0 r) (fun ω ↦ err w r (P ω))

def Required (B : Shape) (ε price : ℝ) :=
  ∃ d : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
    (P : Ω → Tree (V d)), ReliableFull B ε σ P →
    ∃ w : Full (V d) (V d) B, ENNReal.ofReal price < ∫⁻ ω, (cost w (P ω) : ℝ≥0∞) ∂σ

theorem Required.reduce {B : Shape} {p q : ℝ} (h : Required B ε p) (hu : q ≤ p) :
    Required B ε q := by
  obtain ⟨d,h⟩ := h
  refine ⟨d,?_⟩
  intro Ω _ σ _ P hp
  obtain ⟨w,hw⟩ := h Ω σ P hp
  exact ⟨w,(ENNReal.ofReal_le_ofReal hu).trans_lt hw⟩

theorem Distribution.required {B : Shape} (D : Distribution d T B ε) (he : 0 < ε) :
    Required B ε (((T:ℝ)+1)/32) := by
  refine ⟨d,?_⟩
  intro Ω _ σ _ P hp
  have hh (u) := hp (D.w u) (D.r u) (D.saddle u).unique.1
  obtain ⟨u,h⟩ := D.expected (σ:=σ) he P (fun u ↦ (hh u).1)
    (fun u ↦ (hh u).2.1) (fun u ↦ (hh u).2.2)
  exact ⟨D.w u,h⟩

def RequiredG (A : Params) (ε price : ℝ) :=
  ∃ d : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
    (P : Ω → Tree (V d)), Reliable A ε σ P →
    ∃ w : Instance (V d) (V d) A, w.f = quad A.μx ∧ w.g = quad A.μy ∧
      ENNReal.ofReal price < ∫⁻ ω, (validCost A w (P ω) : ℝ≥0∞) ∂σ

theorem Required.transfer {A : Params} {p : ℝ} (h : Required (combined A) ε p) :
    RequiredG A ε p := by
  obtain ⟨d,h⟩ := h
  refine ⟨d,?_⟩
  intro Ω _ σ _ P hp
  let Q := fun ω ↦ (P ω).emulate (combined A)
  have hc (w : Full (V d) (V d) (combined A)) (ω) :
      cost w (Q ω) = validCost A (loosen w) (P ω) := (Plan.emulate_exact w (P ω)).2
  have hr : ReliableFull (combined A) ε σ Q := by
    intro w r hs
    have hu := hp (loosen w) r rfl rfl
      (show SaddleAt w.separate.objective r by rwa [Full.same_objective])
    have hh (ω) : err w r (Q ω) = validError A (loosen w) r (P ω) := by
      unfold Q;rw [err,(Plan.emulate_exact w (P ω)).1];rfl
    simp only [hh,hc]
    exact hu
  obtain ⟨w,hw⟩ := h Ω σ Q hr
  simp only [hc] at hw
  exact ⟨loosen w,rfl,rfl,hw⟩

def tight (B : Shape) : Shape :=
  ⟨B.μx,B.μy,B.μx,B.μy,B.Lxy,B.hx,B.hy,le_rfl,le_rfl,B.hxy⟩
def widen (B : Shape) (w : Full (V d) (V d) (tight B)) : Full (V d) (V d) B where
  F := w.F
  gx := w.gx
  gy := w.gy
  grad_x := w.grad_x
  grad_y := w.grad_y
  sc_x := w.sc_x
  sc_y := w.sc_y
  lip_x x y u v := (w.lip_x x y u v).trans
    (add_le_add (mul_le_mul_of_nonneg_right B.hLx (norm_nonneg _)) le_rfl)
  lip_y x y u v := (w.lip_y x y u v).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right B.hLy (norm_nonneg _)))

theorem Required.widen {B : Shape} {p : ℝ} (h : Required (tight B) ε p) :
    Required B ε p := by
  obtain ⟨d,h⟩ := h
  refine ⟨d,?_⟩
  intro Ω _ σ _ P hp
  obtain ⟨w,hw⟩ := h Ω σ P (fun w r hr ↦ hp (Sample.widen B w) r hr)
  exact ⟨Sample.widen B w,hw⟩

def large (B : Shape) := 4 ≤ max (scaleD B) (zval B)
def covered (B : Shape) := B.Lxy ≤ √(B.Lx*B.Ly) ∨ ¬ large B

def FinitePrice (B : Shape) (ε p : ℝ) :=
  ∃ (T d : ℕ), p ≤ ((T:ℝ)+1)/32 ∧ Nonempty (Distribution d T B ε)

theorem FinitePrice.lower {B : Shape} {p q : ℝ} (h : FinitePrice B ε p) (hu : q ≤ p) :
    FinitePrice B ε q := by
  obtain ⟨T,d,hb,D⟩ := h
  exact ⟨T,d,hu.trans hb,D⟩

theorem FinitePrice.required {B : Shape} {p : ℝ} (h : FinitePrice B ε p) (he : 0 < ε) :
    Required B ε p := by
  obtain ⟨T,d,hb,⟨D⟩⟩ := h
  exact (D.required he).reduce hb

theorem finite_base : ∃ L : ℝ, 0 < L ∧ ∀ (B : Shape) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    covered B → FinitePrice B ε (Full.complexity B * multiplier B ε / L) := by
  obtain ⟨K,hK,h⟩ := random_range
  let L := 32*K+256
  have hL : 0 < L := by unfold L;positivity
  refine ⟨L,hL,?_⟩
  intro B ε he hu hc
  rcases hc with hw|hs
  · obtain ⟨T,d,ht,⟨D⟩⟩ := h B ε he hu ((width B).mpr hw)
    refine ⟨T,d,?_,⟨D⟩⟩
    rw [div_le_iff₀ hL];unfold L;linarith [Nat.cast_nonneg (α:=ℝ) T]
  · obtain ⟨d,D,_⟩ := random_zero B he hu
    refine ⟨0,d,?_,⟨D⟩⟩
    have hf : multiplier B ε = 1 := if_neg hs
    rw [hf,mul_one,div_le_iff₀ hL]
    have h8 : Full.complexity B ≤ 8 := by
      obtain ⟨ha,hb,hc,_,hy⟩ := basic B
      obtain ⟨hd,hz⟩ := max_lt_iff.mp (lt_of_not_ge hs)
      apply sqrt_le_iff.mpr
      refine ⟨by norm_num,?_⟩
      change xval B+yval B+zval B*√(xval B*yval B)+zval B^2 ≤ _
      have ht := mul_le_mul_of_nonneg_left (hy.trans hd.le) hc
      obtain ⟨hx,hy'⟩ := max_lt_iff.mp hd
      nlinarith
    unfold L;norm_num;linarith

theorem certified : ∃ L : ℝ, 0 < L ∧ ∀ (B : Shape) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    covered B → Required B ε (Full.complexity B * multiplier B ε / L) := by
  obtain ⟨L,hL,h⟩ := finite_base
  exact ⟨L,hL,fun B ε he hu hc ↦ (h B ε he hu hc).required he⟩

theorem strong_only (B : Shape) (hc : ¬covered B) :
    2 ≤ zval B ∧ Full.complexity B ≤ 2*zval B ∧ large B := by
  obtain ⟨h,hb'⟩ := not_or.mp hc
  have hlarge := not_not.mp hb'
  have hs := lt_of_not_ge (mt (width B).mp h)
  obtain ⟨ha,hb,hc',_,_⟩ := basic B
  have hm := sq_sqrt (mul_nonneg (zero_le_one.trans ha) (zero_le_one.trans hb))
  have hv : xval B*yval B ≤ zval B^2 :=
    hm.ge.trans (pow_le_pow_left₀ (sqrt_nonneg _) hs.le 2)
  have hx : xval B ≤ zval B^2 := (le_mul_of_one_le_right (by linarith) hb).trans hv
  have hy : yval B ≤ zval B^2 := (le_mul_of_one_le_left (by linarith) ha).trans hv
  refine ⟨?_,?_,hlarge⟩
  · rcases le_max_iff.mp hlarge with hd|hd
    · nlinarith [hd.trans (max_le hx hy)]
    · linarith
  · apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    change xval B+yval B+zval B*√(xval B*yval B)+zval B^2 ≤ _
    linarith only [hx,hy,mul_le_mul_of_nonneg_left hs.le hc']


/-- The state after reading t possible replies in chronological order.
The quantification includes transcripts off the actual trajectory. -/
def after (p : Tree (V d)) (t : ℕ) (v : ℕ → Pt d) : Tree (V d) :=
  Nat.rec p (fun i q ↦ step (v i) q) t

def halted : Tree (V d) → Bool
  | .done _ => true
  | .ask _ _ _ => false

/-- Borel decisions on the seed and incoming gradient sequence at every depth.
No measurability on the function space of trees is used. -/
def BorelRules {Ω : Type} [MeasurableSpace Ω] (P : Ω → Tree (V d)) :=
  letI : MeasurableSpace (Pt d) := borel (Pt d)
  ∀ t : ℕ, Measurable (fun z : Ω × (ℕ → Pt d) ↦ nextQuery (after (P z.1) t z.2)) ∧
    Measurable (fun z : Ω × (ℕ → Pt d) ↦ result (after (P z.1) t z.2)) ∧
    Measurable (fun z : Ω × (ℕ → Pt d) ↦ halted (after (P z.1) t z.2))

def JointRequired (B : Shape) (ε price : ℝ) :=
  ∃ d : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
    (P : Ω → Tree (V d)), BorelRules P → ReliableFull B ε σ P →
    ∃ w : Full (V d) (V d) B, ENNReal.ofReal price < ∫⁻ ω, (cost w (P ω) : ℝ≥0∞) ∂σ

theorem JointRequired.reduce {B : Shape} {p q : ℝ} (h : JointRequired B ε p) (hu : q ≤ p) :
    JointRequired B ε q := by
  obtain ⟨d,h⟩ := h
  refine ⟨d,?_⟩
  intro Ω _ σ _ P hr hp
  obtain ⟨w,hw⟩ := h Ω σ P hr hp
  exact ⟨w,(ENNReal.ofReal_le_ofReal hu).trans_lt hw⟩


theorem Required.joint {B : Shape} {p : ℝ} (h : Required B ε p) :
    JointRequired B ε p := by
  obtain ⟨d,h⟩ := h
  exact ⟨d,fun Ω _ σ _ P _ hp ↦ h Ω σ P hp⟩
def JointRequiredG (A : Params) (ε price : ℝ) :=
  ∃ d : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
    (P : Ω → Tree (V d)), BorelRules (fun ω ↦ (P ω).emulate (combined A)) → Reliable A ε σ P →
    ∃ w : Instance (V d) (V d) A, w.f = quad A.μx ∧ w.g = quad A.μy ∧
      ENNReal.ofReal price < ∫⁻ ω, (validCost A w (P ω) : ℝ≥0∞) ∂σ

theorem JointRequired.transfer {A : Params} {p : ℝ} (h : JointRequired (combined A) ε p) :
    JointRequiredG A ε p := by
  obtain ⟨d,h⟩ := h
  refine ⟨d,?_⟩
  intro Ω _ σ _ P hm hp
  let Q := fun ω ↦ (P ω).emulate (combined A)
  have hc (w : Full (V d) (V d) (combined A)) (ω) :
      cost w (Q ω) = validCost A (loosen w) (P ω) := (Plan.emulate_exact w (P ω)).2
  have hr : ReliableFull (combined A) ε σ Q := by
    intro w r hs
    have hu := hp (loosen w) r rfl rfl
      (show SaddleAt w.separate.objective r by rwa [Full.same_objective])
    have hh (ω) : err w r (Q ω) = validError A (loosen w) r (P ω) := by
      unfold Q;rw [err,(Plan.emulate_exact w (P ω)).1];rfl
    simp only [hh,hc]
    exact hu
  obtain ⟨w,hw⟩ := h Ω σ Q hm hr
  simp only [hc] at hw
  exact ⟨loosen w,rfl,rfl,hw⟩

theorem JointRequired.widen {B : Shape} {p : ℝ} (h : JointRequired (tight B) ε p) :
    JointRequired B ε p := by
  obtain ⟨d,h⟩ := h
  refine ⟨d,?_⟩
  intro Ω _ σ _ P hm hp
  obtain ⟨w,hw⟩ := h Ω σ P hm (fun w r hr ↦ hp (Sample.widen B w) r hr)
  exact ⟨Sample.widen B w,hw⟩

/-- The tight case is established by tight_case in CappedTree. -/
def TightCase := ∃ L : ℝ, 0 < L ∧ ∀ (B : Shape), 2 ≤ zval B → ∀ ε : ℝ,
  0 < ε → ε ≤ 1/2 → JointRequired (tight B) ε (zval B*log (1/ε)/L)

theorem conditional_completion (hyp : TightCase) : ∃ L : ℝ, 0 < L ∧
    ∀ (B : Shape) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
      JointRequired B ε (Full.complexity B * multiplier B ε / L) := by
  obtain ⟨K,hK,h⟩ := certified
  obtain ⟨C,hC,hh⟩ := hyp
  let L := K+4*C
  have hL : 0 < L := by unfold L;positivity
  refine ⟨L,hL,?_⟩
  intro B ε he hu
  have hf : 1 ≤ multiplier B ε := (factor_bounds _ _ _ he hu).1
  have hn := mul_nonneg (show 0 ≤ Full.complexity B from sqrt_nonneg _) (zero_le_one.trans hf)
  by_cases hc : covered B
  · exact (h B ε he hu hc).joint.reduce (div_le_div_of_nonneg_left hn hK (by unfold L;linarith))
  obtain ⟨hz,hb,hs⟩ := strong_only B hc
  apply (hh B hz ε he hu).widen.reduce
  have he' : multiplier B ε = 2*log (1/ε) := if_pos hs
  rw [he',div_le_div_iff₀ hL hC]
  have hpos : 0 ≤ log (1/ε) := by linarith [log_half he hu]
  unfold L
  linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ log (1/ε)*C by positivity),
    show 0 ≤ zval B*log (1/ε)*K from mul_nonneg (mul_nonneg (by linarith) hpos) hK.le]
end Sample
end Saddle.Hard
