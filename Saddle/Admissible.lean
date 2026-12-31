import Saddle.Initial
import Saddle.RandomChain

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

variable {a b c δ M A H : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F G : E → ℝ}
variable {f : V d → V d → ℝ} {g h : V d → V d → V d}

theorem supported_inner {x v : V d} (hx : x ∈ coordPrefix d k) (hv : keep k v = 0) :
    ⟪x,v⟫ = 0 := by
  rw [PiLp.inner_apply]
  refine sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i.val < k
  · have hh := congrArg (fun z : V d ↦ z i) hv
    change (if i.val < k then v i else 0) = 0 at hh
    rw [if_pos hi] at hh
    simp [hh]
  · simp [hx i (not_lt.mp hi)]

theorem in_prefix {x : V d} (h : keep k x = x) : x ∈ coordPrefix d k := by
  intro i hi
  have hh := congrArg (fun z : V d ↦ z i) h.symm
  change x i = if i.val < k then x i else 0 at hh
  rwa [if_neg (not_lt.mpr hi)] at hh

theorem flat_of_support (hf : Good a b c f g h)
    (hs : ∀ (k : ℕ) (x y : V d), x ∈ coordPrefix d k → y ∈ coordPrefix d k →
      g x y ∈ coordPrefix d (k+1) ∧ h y x ∈ coordPrefix d (k+1)) :
    Flat (residual f) := by
  intro k z v hz hv
  have hx := in_prefix (show keep k z.fst = z.fst from congrArg (fun t : Pt d ↦ t.fst) hz)
  have hy := in_prefix (show keep k z.snd = z.snd from congrArg (fun t : Pt d ↦ t.snd) hz)
  have h1 : keep (k+1) v.fst = 0 := congrArg (fun t : Pt d ↦ t.fst) hv
  have h2 : keep (k+1) v.snd = 0 := congrArg (fun t : Pt d ↦ t.snd) hv
  have hf0 : Ds (fn f) z v = 0 := by
    conv_lhs => rw [split v]
    rw [Ds,map_add]
    change Ds (fn f) z (X v.fst) + Ds (fn f) z (Y v.snd) = 0
    rw [full_DX hf,full_DY hf,supported_inner (hs k _ _ hx hy).1 h1,
      supported_inner (hs k _ _ hx hy).2 h2];ring
  have hb := ((hess_jet sm_base z v).unique (base_jet z v)).1
  rw [(res_derivatives hf z v).1,hf0,hb,supported_inner (prefix_mono d (Nat.le_succ k) hx) h1,
    supported_inner (prefix_mono d (Nat.le_succ k) hy) h2]
  ring

structure CurvatureOK (a b c : ℝ) (J : Pt d → ℝ) : Prop where
  sm : ∀ n : ℕ, ContDiff ℝ n J
  xx : ∀ z v, ‖v‖^2 ≤ Hess J z (X v) (X v) ∧ Hess J z (X v) (X v) ≤ a*‖v‖^2
  yy : ∀ z v, ‖v‖^2 ≤ -Hess J z (Y v) (Y v) ∧ -Hess J z (Y v) (Y v) ≤ b*‖v‖^2
  xy : ∀ z u v, |Hess J z (X u) (Y v)| ≤ c*‖u‖*‖v‖

theorem restore {J : Pt d → ℝ} (hj : ∀ n : ℕ, ContDiff ℝ n J)
    (_ha : 1 ≤ a) (_hb : 1 ≤ b) (hc : 1 ≤ c)
    (h : Control M (2*a-2) (2*b-2) (2*c) (1/2) (fun z ↦ J z - baseline z)) :
    CurvatureOK (3*a) (3*b) (3*c) J := by
  let G := fun z ↦ J z - baseline z
  have he (z v : Pt d) : Hess G z v v = Hess J z v v - Hess baseline z v v :=
    ((hess_jet h.sm z v).unique ((hess_jet (hj 2) z v).sub (hess_jet sm_base z v))).2
  have hw (z u v : Pt d) : Hess G z u v = Hess J z u v - Hess baseline z u v := by
    have hh := polar h.sm z u v
    change Hess G z _ _ - Hess G z _ _ = 4*Hess G z u v at hh
    rw [he,he] at hh
    linarith only [hh,polar (hj 2) z u v,polar sm_base z u v]
  change Control _ _ _ _ _ G at h
  refine ⟨hj,?_,?_,?_⟩
  · intro z v
    have hh := h.xx z (X v) rfl
    rw [he,xnorm,(base_blocks z v 0).1] at hh
    constructor <;> linarith only [hh,sq_nonneg ‖v‖,mul_le_mul_of_nonneg_right _ha (sq_nonneg ‖v‖)]
  · intro z v
    have hh := h.yy z (Y v) rfl
    rw [he,ynorm,(base_blocks z 0 v).2.1] at hh
    constructor <;> linarith only [hh,sq_nonneg ‖v‖,mul_le_mul_of_nonneg_right _hb (sq_nonneg ‖v‖)]
  · intro z u v
    have hh := h.xy z (X u) (Y v) rfl rfl
    rw [hw,xnorm,ynorm,(base_blocks z u v).2.2,sub_zero] at hh
    exact hh.trans (by gcongr;linarith)

theorem radii {F : V (m+1) → V (m+1) → ℝ} {U V' : V (m+1) → V (m+1) → V (m+1)}
    (hf : Good a b c F U V') (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hs : Flat (residual F)) (p : Pt (m+1)) :
    ∃ H, 0 < H ∧ ∀ η, 0 < η → ∃ A, ‖p‖ < A ∧
      ∀ d, m+1 ≤ d → ∀ u : World d,
      CurvatureOK (3*a) (3*b) (3*c) (localize A H η (residual F) u) := by
  obtain ⟨s,t,hs'⟩ := finite_caps
  let M := ceiling a b c
  let H := max 1 ((12*s+4*t)*(M+1)/allowance m)
  have hh : 1 ≤ H := le_max_left _ _
  have hp := allowance_pos m
  have hH : (12*s+4*t)*(M+1) ≤ allowance m*H := by
    rw [mul_comm (allowance m),← div_le_iff₀ hp];exact le_max_right _ _
  have hr : Rates M (2*a-2) (2*b-2) (2*c) :=
    ⟨by unfold M ceiling;linarith,by linarith,by linarith,by linarith⟩
  refine ⟨H,by linarith,?_⟩
  intro η hη
  let R := ‖fderiv ℝ (stage (cutoff η H) (residual F) m) 0‖
  let A := ‖p‖+R+1
  have hp' : ‖p‖ < A := by unfold A R;linarith [norm_nonneg (fderiv ℝ (stage (cutoff η H) (residual F) m) 0)]
  have hv : R < A := by unfold A;linarith [norm_nonneg p]
  refine ⟨A,hp',?_⟩
  intro d hd u
  have ha' : 0 < A := (norm_nonneg _).trans_lt hp'
  exact restore (fun n ↦ sm_embedded ha' (by linarith) hη (res_sm hf n) u) ha hb hc
    (accumulated hr hs' hh hη hH (initial hf ha hb (by linarith)) hs
      (by simp [residual,fn,baseline]) hv hd u)
end Sample
end Saddle.Hard
