import Saddle.SlideTrace

/-!
# Pathwise recursive potential and exact telescoping of all warm starts
-/

noncomputable section
namespace Saddle.Stochastic.Sliding
open MeasureTheory
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

def progress : List (Pair X) → ℕ → ℝ
  | [], _ => 1
  | p :: _, i => p.share i

theorem progress_horizon (ps : List (Pair X)) : progress ps (horizon ps) = 1 := by
  cases ps with
  | nil => rfl
  | cons p ps => exact p.share_one

def cert (ps : List (Pair X)) (i : ℕ) (r b H : ℝ) (o a : X)
    (W D : ℕ → X) (m u : X) : ℝ :=
  progress ps i * gap ps r H o a u m - r^2 * (stored ps b W u - stored ps b D u)

private theorem store_change (p : Pair X) (ps : List (Pair X)) (i : ℕ)
    (b : ℝ) (V D : ℕ → X) (x u : X) :
    stored (p::ps) b V u - stored (p::ps) b
        (fun j ↦ Nat.casesOn (motive := fun _ ↦ X) j x D) u =
      p.share (i+1) * alpha i ^ 2 *
        (p.gain b/2 * (‖V 0-u‖^2 - ‖x-u‖^2) +
          (stored ps (b*w p.T) (fun j ↦ V (j+1)) u - stored ps (b*w p.T) D u)) := by
  rw [p.share_scale, stored, stored]
  change _ - (p.gain b / 2 * ‖x-u‖^2 + stored ps (b*w p.T) D u) / w p.T^2 = _
  ring

/-- Each updated level contributes exactly one fee and the full inner
certificate. Every deeper start is copied from the preceding inner run. -/
theorem transfer (p : Pair X) (ps : List (Pair X)) {i : ℕ} (hi : i < p.T)
    {r b H : ℝ} (hr : 0 < r) (hb : 0 < b) (hH : 0 ≤ H) (hrb : 1 ≤ r*b)
    (o a u m y e : X) (W V D : ℕ → X) (hz : p.τ = 0 → e = 0) :
    cert (p::ps) (i+1) r b H o a W
      (fun j ↦ Nat.casesOn (motive := fun _ ↦ X) j (correct p (stepSize p r b i) (V 0) y) D)
      (mix (alpha i) y m) u ≤
    cert (p::ps) i r b H o a W V m u + p.share (i+1) *
      (cert ps (horizon ps) (r*alpha i) (b*w p.T) (H+stepSize p r b i)
        (shift r (alpha i) o m)
        (push p (r*alpha i) (stepSize p r b i) (shift r (alpha i) o m) a (V 0) e)
        (fun j ↦ V (j+1)) D y u + payment p (r*alpha i) u (V 0) e) := by
  have ht := alpha_pos i
  have hs := mul_pos hr ht
  have hη : 0 < stepSize p r b i := mul_pos hs (p.gain_pos hb)
  have hc := (p.curvature hrb hi).1
  have hm := gap_mix (p::ps) hr hH ht (alpha_le i) o a u y m
  have hd := descend p ps hs hη hc H (shift r (alpha i) o m) a (V 0) y u e hz
  have hh := mul_le_mul_of_nonneg_left (hm.trans (add_le_add_right hd _))
    (show 0 ≤ p.share (i+1) by unfold Pair.share; positivity)
  have hs' := congrArg (r^2 * ·) (store_change p ps i b V D (correct p (stepSize p r b i) (V 0) y) u)
  unfold cert
  rw [progress_horizon, progress, progress, ← p.share_step i]
  unfold stepSize payment at *
  linarith only [hh,hs']

theorem leaf_cert {r b H : ℝ} (hH : 0 < H) (o a u : X) (W : ℕ → X) :
    cert [] 0 r b H o a W W ((-H⁻¹) • a) u = 0 := by
  simp [cert,gap,ops,pref,funcs,smul_smul,hH.ne']

theorem start_cert (p : Pair X) (ps : List (Pair X)) (r b H : ℝ)
    (o a u : X) (W : ℕ → X) :
    cert (p::ps) 0 r b H o a W W (W 0) u = 0 := by
  simp [cert,progress,Pair.share,w]

end Saddle.Stochastic.Sliding
