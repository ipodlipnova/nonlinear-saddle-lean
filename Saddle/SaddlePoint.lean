import Saddle.Instance

/-! A zero gives the unique *global* saddle point in the original coordinates. -/
noncomputable section
namespace Saddle.Oracle

open Saddle.Energy Saddle.Budgets Saddle.Normalization Real Set
open scoped RealInnerProductSpace
variable {X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

def toScaled (A : Params) (z : Pair X Y) :=
  pair (√A.μx • z.fst) (√A.μy • z.snd)
def fromScaled (A : Params) (z : Pair X Y) :=
  pair (unscale A.μx z.fst) (unscale A.μy z.snd)
def distance (A : Params) (z v : Pair X Y) :=
  √(A.μx * ‖z.fst-v.fst‖^2 + A.μy * ‖z.snd-v.snd‖^2)

def SaddleAt (F : X → Y → ℝ) (r : Pair X Y) : Prop :=
  ∀ x y, F r.fst y ≤ F r.fst r.snd ∧ F r.fst r.snd ≤ F x r.snd

def StrictAt (A : Params) (F : X → Y → ℝ) (r : Pair X Y) : Prop :=
  ∀ x y, F r.fst y + A.μy/2*‖y-r.snd‖^2 ≤ F r.fst r.snd ∧
    F r.fst r.snd + A.μx/2*‖x-r.fst‖^2 ≤ F x r.snd

variable {A : Params}

omit [InnerProductSpace ℝ X] [InnerProductSpace ℝ Y] in
theorem StrictAt.unique {F : X → Y → ℝ} {r : Pair X Y} (h : StrictAt A F r) :
    SaddleAt F r ∧ ∀ z, SaddleAt F z → z = r := by
  constructor
  · intro x y
    obtain ⟨hl,hu⟩ := h x y
    exact ⟨(le_add_of_nonneg_right (mul_nonneg (half_pos A.hy).le (sq_nonneg _))).trans hl,
      (le_add_of_nonneg_right (mul_nonneg (half_pos A.hx).le (sq_nonneg _))).trans hu⟩
  · intro z hz
    obtain ⟨hl,hu⟩ := h z.fst z.snd
    have hc := (hz r.fst r.snd).1.trans (hz r.fst r.snd).2
    have hx := mul_nonneg (half_pos A.hx).le (sq_nonneg ‖z.fst-r.fst‖)
    have hy := mul_nonneg (half_pos A.hy).le (sq_nonneg ‖z.snd-r.snd‖)
    apply same_pair
    · have h0 : A.μx/2 * ‖z.fst-r.fst‖^2 = 0 := by linarith
      simpa [sub_eq_zero] using (mul_eq_zero.mp h0).resolve_left (half_pos A.hx).ne'
    · have h0 : A.μy/2 * ‖z.snd-r.snd‖^2 = 0 := by linarith
      simpa [sub_eq_zero] using (mul_eq_zero.mp h0).resolve_left (half_pos A.hy).ne'

theorem round_trip (A : Params) (z : Pair X Y) : toScaled A (fromScaled A z) = z := by
  have hx := (sqrt_pos_of_pos A.hx).ne'
  have hy := (sqrt_pos_of_pos A.hy).ne'
  apply same_pair <;> simp [toScaled, fromScaled, pair, unscale, smul_smul, hx, hy]

theorem distance_scaled (A : Params) (u v : Pair X Y) :
    ‖toScaled A u - toScaled A v‖ = distance A u v := by
  rw [WithLp.prod_norm_eq_of_L2]
  exact congrArg sqrt (scaled_error A.hx A.hy u.fst v.fst u.snd v.snd)

theorem distance_original {ε : ℝ} (A : Params) (u v r : Pair X Y)
    (h : ‖v-r‖ ≤ ε*‖toScaled A u-r‖) :
    distance A (fromScaled A v) (fromScaled A r) ≤ ε * distance A u (fromScaled A r) := by
  rwa [← distance_scaled, ← distance_scaled, round_trip, round_trip]

variable [CompleteSpace X] [CompleteSpace Y]

namespace Instance
variable (w : Instance X Y A)

def objective (x : X) (y : Y) := w.f x + w.G x y - w.g y

abbrev normalized (A : Params) (w : Instance X Y A) :=
  (link A).field (p A) (q A) w

omit [CompleteSpace X] in
theorem eliminate {μ : ℝ} (hμ : 0 < μ) (z u v : X)
    (h : z + (1/√μ) • u + ((1/√μ) • v - z) = 0) : v + u = 0 := by
  have h' : (1/√μ) • (v+u) = 0 := by rw [smul_add,← h]; abel
  exact (smul_eq_zero.mp h').resolve_left (by positivity)

theorem strict (r : Pair X Y) (hr : normalized A w r = 0) :
    StrictAt A w.objective (fromScaled A r) := by
  let z := fromScaled A r
  have hx : w.df z.fst + w.gx z.fst z.snd = 0 :=
    eliminate A.hx r.fst _ _ (congrArg (fun v : Pair X Y ↦ v.fst) hr)
  have hy : w.dg z.snd + w.gy z.fst z.snd = 0 :=
    eliminate A.hy r.snd _ _ (congrArg (fun v : Pair X Y ↦ v.snd) hr)
  intro x y
  have h1 := lower_model w.grad_f w.sc_f z.fst x
  have h2 := lower_model w.grad_g w.sc_g z.snd y
  have h3 := (w.modelX z.snd z.fst x).1
  have h4 := (w.modelY z.fst z.snd y).1
  have h5 := congrArg (fun u : X ↦ ⟪u,x-z.fst⟫) hx
  have h6 := congrArg (fun v : Y ↦ ⟪v,y-z.snd⟫) hy
  simp only [inner_add_left,inner_zero_left,zero_div,zero_mul,add_zero] at h3 h4 h5 h6
  change w.objective z.fst y + A.μy/2*‖y-z.snd‖^2 ≤ w.objective z.fst z.snd ∧
    w.objective z.fst z.snd + A.μx/2*‖x-z.fst‖^2 ≤ w.objective x z.snd
  unfold objective
  constructor <;> linarith only [h1,h2,h3,h4,h5,h6]

theorem saddle_exists : ∃! r, SaddleAt w.objective r := by
  obtain ⟨r, hr⟩ := (link A).root (p A) (q A) w
  exact ⟨fromScaled A r, (w.strict r hr).unique⟩

end Instance
end Saddle.Oracle
