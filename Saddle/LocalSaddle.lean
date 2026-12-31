import Saddle.SmoothCut

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}


variable {A H : ℝ} {F : V (m+1) → V (m+1) → ℝ} {p : Pt (m+1)}
def residual (F : V d → V d → ℝ) (z : Pt d) := 2*(fn F z - fn F 0)-baseline z
def localSaddle (J : Pt d → ℝ) (z : Pt d) :=
  IsLocalMin (fun x ↦ J (pair x z.snd)) z.fst ∧
  IsLocalMin (fun y ↦ -J (pair z.fst y)) z.snd

theorem read_bound (hm : m+1 ≤ d) (u : Perm d) (x : V d) :
    ‖readPart m u x‖^2 ≤ ‖x‖^2 := by
  let w : World d := (u,u)
  let z := pair x x
  have he : mass 0 (readAt m w z) ≤ ‖z‖^2 := by
    rw [read_mass hm,hidden,Nat.Ico_zero_eq_range]
    exact subset_energy _ (range_mono hm) w z
  rw [mass,Nat.Ico_zero_eq_range,energy,WithLp.prod_norm_eq_of_L2,
    WithLp.prod_norm_eq_of_L2,sq_sqrt (by positivity),sq_sqrt (by positivity)] at he
  change ‖readPart m u x‖^2 + ‖readPart m u x‖^2 ≤ ‖x‖^2 + ‖x‖^2 at he
  linarith

theorem unaffected (ha : ‖p‖ < A) (hh : 0 < H) (hη : 0 < η) (hm : m+1 ≤ d)
    (ht : η^2*exp (2*H) < mass m p) (f : Pt (m+1) → ℝ) (u : World d) :
    localize A H η f u =ᶠ[𝓝 (plant u p)] fun z ↦ baseline z + f (readAt m u z) := by
  have hr : ‖plant u p‖ < A := (plant_norm hm _ p).trans_lt ha
  have he : η^2*exp (2*H) < hidden m m u (plant u p) := by
    rwa [← read_mass hm,read_write hm]
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hr),
    (hidden_cont u).continuousAt.eventually (lt_mem_nhds he)] with y hy hy'
  have hg : η^2*exp (2*H) ≤ mass m (readAt m u y) := by rw [read_mass hm];exact le_of_lt hy'
  rw [localize,inside ((norm_nonneg _).trans_lt ha) hh (pow_le_pow_left₀ (norm_nonneg _) hy.le 2),
    one_mul,unchanged hη hh f m _ hg]

theorem local_certificate (ha : ‖p‖ < A) (hh : 0 < H) (hη : 0 < η) (hm : m+1 ≤ d)
    (ht : η^2*exp (2*H) < mass m p) (hs : SaddleAt F p) (u : World d) :
    localSaddle (localize A H η (residual F) u) (plant u p) := by
  let z := plant u p
  let J := localize A H η (residual F) u
  have he := unaffected ha hh hη hm ht (residual F) u
  have hx : readPart m u.1 z.fst = p.fst := congrArg (fun t : Pt (m+1) ↦ t.fst) (read_write hm u p)
  have hy : readPart m u.2 z.snd = p.snd := congrArg (fun t : Pt (m+1) ↦ t.snd) (read_write hm u p)
  have hc : ‖z.fst‖^2 + ‖z.snd‖^2 = ‖p.fst‖^2 + ‖p.snd‖^2 := by
    have hu := congrArg (· ^2) (plant_norm hm u p)
    rwa [WithLp.prod_norm_eq_of_L2,WithLp.prod_norm_eq_of_L2,sq_sqrt (by positivity),
      sq_sqrt (by positivity)] at hu
  have h1 := read_bound hm u.1 z.fst
  have h2 := read_bound hm u.2 z.snd
  rw [hx] at h1
  rw [hy] at h2
  have hj : J z = 2*(F p.fst p.snd - fn F 0) := by
    have h0 := he.eq_of_nhds
    rw [read_write hm,residual] at h0
    change J z = (‖z.fst‖^2 - ‖z.snd‖^2) +
      (2*(F p.fst p.snd-fn F 0)-(‖p.fst‖^2 - ‖p.snd‖^2)) at h0
    linarith only [h1,h2,hc,h0]
  have hev : ∀ᶠ t in 𝓝 z, J t = ‖t.fst‖^2-‖t.snd‖^2 +
      (2*(F (readPart m u.1 t.fst) (readPart m u.2 t.snd)-fn F 0)-
      (‖readPart m u.1 t.fst‖^2 - ‖readPart m u.2 t.snd‖^2)) := he
  have hp' := (WithLp.prodContinuousLinearEquiv 2 ℝ (V d) (V d)).symm.continuous
  constructor
  · have hm' : Tendsto (fun x ↦ pair x z.snd) (𝓝 z.fst) (𝓝 z) :=
      (hp'.comp (continuous_id.prodMk continuous_const)).continuousAt
    change ∀ᶠ x in 𝓝 z.fst, J z ≤ J (pair x z.snd)
    filter_upwards [hm'.eventually hev] with x h
    change J (pair x z.snd) = ‖x‖^2-‖z.snd‖^2 +
      (2*(F (readPart m u.1 x) (readPart m u.2 z.snd)-fn F 0)-
      (‖readPart m u.1 x‖^2 - ‖readPart m u.2 z.snd‖^2)) at h
    rw [hy] at h
    linarith only [hj,h,h1,h2,hc,(hs (readPart m u.1 x) p.snd).2,read_bound hm u.1 x]
  · have hm' : Tendsto (fun y ↦ pair z.fst y) (𝓝 z.snd) (𝓝 z) :=
      (hp'.comp (continuous_const.prodMk continuous_id)).continuousAt
    change ∀ᶠ y in 𝓝 z.snd, -J z ≤ -J (pair z.fst y)
    filter_upwards [hm'.eventually hev] with y h
    change J (pair z.fst y) = ‖z.fst‖^2-‖y‖^2 +
      (2*(F (readPart m u.1 z.fst) (readPart m u.2 y)-fn F 0)-
      (‖readPart m u.1 z.fst‖^2 - ‖readPart m u.2 y‖^2)) at h
    rw [hx] at h
    linarith only [hj,h,h1,h2,hc,(hs p.fst (readPart m u.2 y)).1,read_bound hm u.2 y]

end Sample
end Saddle.Hard
