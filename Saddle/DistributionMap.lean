import Saddle.RandomDiagonal

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

variable {a b c δ M A H : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F G : E → ℝ}

open Saddle.Hard.Axis Saddle.Normalization
variable {B B' : Shape}

abbrev Recode (d : ℕ) := Pt d → ℝ → Pt d → ℝ × Pt d
def redo (new : Recode d) (ask : History (V d) → Pt d) : History (V d) → History (V d)
  | [] => []
  | r :: rs =>
    let l := redo new ask rs
    let z := ask l
    (z,new z r.2.1 r.2.2) :: l

theorem redo_exact (convert : Pt d → Pt d) (new : Recode d)
    (w : Full (V d) (V d) B) (v : Full (V d) (V d) B')
    (h : ∀ z, new z (w.F (convert z).fst (convert z).snd) (w.reply (convert z)) =
       (v.F z.fst z.snd,v.reply z)) (ask : History (V d) → Pt d) (t : ℕ) :
    redo new ask (observations w (convert ∘ ask ∘ redo new ask) t) = observations v ask t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [observations,observations]
    simp only [redo,Function.comp_apply,ih,h]

def custom (B : Shape) (J : V d → ℝ) (g : V d → V d) (hj : ∀ x, HasGradientAt J (g x) x)
    (hs : StrongConvexOn Set.univ B.μx J) (hl : ∀ x y, ‖g x - g y‖ ≤ B.Lx*‖x-y‖) :
    Full (V d) (V d) B where
  F x y := J x - quad B.μy y
  gx x _ := g x
  gy _ y := B.μy • y
  grad_x y x := by rw [hasGradientAt_iff_hasFDerivAt];exact (hj x).hasFDerivAt.sub_const _
  grad_y x y := by
    simp only [neg_sub]
    rw [hasGradientAt_iff_hasFDerivAt];exact (quad_grad B.μy y).hasFDerivAt.sub_const _
  sc_x y := by
    rw [strongConvexOn_iff_convex]
    have he := (strongConvexOn_iff_convex.mp hs).add_const (-quad B.μy y)
    convert! he using 1
    funext x;simp only [Pi.add_apply];ring
  sc_y x := by
    simp only [neg_sub]
    rw [strongConvexOn_iff_convex]
    convert! convexOn_const (-(J x)) (convex_univ (𝕜:=ℝ) (E:=V d)) using 1
    funext y;unfold quad;ring
  lip_x x y u v := (hl x u).trans (le_add_of_nonneg_right (mul_nonneg B.hxy (norm_nonneg _)))
  lip_y x y u v := (quad_lip B.hy.le y v).trans
    ((mul_le_mul_of_nonneg_right B.hLy (norm_nonneg _)).trans
      (le_add_of_nonneg_left (mul_nonneg B.hxy (norm_nonneg _))))

def isolated (B : Shape) (w : Full (V d) (V d) B') (hx : B'.μx = B.μx)
    (hl : B'.Lx = B.Lx) : Full (V d) (V d) B :=
  custom B (fun x ↦ w.F x 0) (fun x ↦ w.gx x 0) (w.grad_x 0)
    (by rw [← hx];exact w.sc_x 0) (fun x y ↦ by rw [← hl];simpa using w.lip_x x 0 y 0)

def Distribution.isolate (D : Distribution d T B' ε) (hx : B'.μx = B.μx)
    (hy : B'.μy = B.μy) (hl : B'.Lx = B.Lx) (hs : ∀ u, (D.r u).snd = 0) :
    Distribution d T B ε where
  w u := isolated B (D.w u) hx hl
  r := D.r
  smooth u := by
    have h := D.smooth u
    unfold SmoothPayoff at h ⊢
    exact (h.comp (contDiff_fst.prodMk (contDiff_const (c:=(0 : V d))))).sub
      (contDiff_const.mul (contDiff_snd.norm_sq (𝕜:=ℝ)))
  saddle u := by
    intro x y
    have hu := ((D.saddle u) x y).2
    rw [hs,show B'.params.μx = B.μx from hx] at hu
    change (D.w u).F (D.r u).fst 0 - quad B.μy y + B.μy/2*‖y-(D.r u).snd‖^2 ≤
        (D.w u).F (D.r u).fst 0 - quad B.μy (D.r u).snd ∧
        (D.w u).F (D.r u).fst 0 - quad B.μy (D.r u).snd + B.μx/2*‖x-(D.r u).fst‖^2 ≤
        (D.w u).F x 0 - quad B.μy (D.r u).snd
    rw [hs,sub_zero]
    constructor
    · simp [quad]
    · linarith only [hu]
  pos u := by simpa only [distance,Shape.params,hx,hy] using D.pos u
  failure ask out := by
    let convert := fun z : Pt d ↦ X z.fst
    let new : Recode d := fun z f v ↦ (f-quad B.μy z.snd,pair v.fst (B.μy • z.snd))
    have ht (u) := redo_exact convert new (D.w u) (isolated B (D.w u) hx hl)
      (fun z ↦ rfl) ask T
    have he := D.failure (convert ∘ ask ∘ redo new ask) (out ∘ redo new ask)
    simp only [Function.comp_apply,ht,distance,Shape.params,hx,hy] at he
    exact he

def broad (B : Shape) : Shape :=
  ⟨B.μx,B.μy,B.Lx,3*B.μy,3*√(B.μx*B.μy),B.hx,B.hy,B.hLx,
    by linarith [B.hy],by positivity⟩

theorem random_x (B : Shape) (hx : 4 ≤ B.Lx/B.μx) (he : 0 < ε) (hu : ε ≤ 1/2) :
    ∃ (T d : ℕ) (D : Distribution d T B ε),
      (∀ u, (D.r u).snd = 0) ∧ √(B.Lx/B.μx)*log (1/ε) ≤ 256*((T:ℝ)+1) := by
  let a := B.Lx/B.μx/3
  have ha : 4/3 ≤ a := by unfold a;linarith
  obtain ⟨d,D,hp⟩ := diagonal_family (show 1 < a by linarith) he hu
  have h1 : 3*a ≤ (broad B).Lx/(broad B).μx := by change 3*a ≤ B.Lx/B.μx;unfold a;linarith
  have h2 : (3:ℝ)*1 ≤ (broad B).Ly/(broad B).μy := by
    change 3*1 ≤ 3*B.μy/B.μy
    rw [mul_div_cancel_right₀ _ B.hy.ne',mul_one]
  have h3 : (3:ℝ)*1 ≤ (broad B).Lxy/√((broad B).μx*(broad B).μy) := by
    have hn := (sqrt_pos.mpr (mul_pos B.hx B.hy)).ne'
    change 3*1 ≤ 3*√(B.μx*B.μy)/√(B.μx*B.μy)
    rw [mul_div_cancel_right₀ _ hn,mul_one]
  let Z := D.transport h1 h2 h3 (by norm_num)
  have hz (u) : (Z.r u).snd = 0 := by
    change unscale B.μy (writePart u.2 D.p.snd) = 0
    rw [hp,show writePart u.2 (0 : V _) = 0 by apply PiLp.ext;intro i;simp [writePart]]
    simp [unscale]
  refine ⟨_,d,Z.isolate (B:=B) rfl rfl rfl hz,hz,?_⟩
  have hi : √(B.Lx/B.μx) ≤ 2*√a := by
    apply sqrt_le_iff.mpr
    rw [mul_pow,sq_sqrt (by linarith : 0 ≤ a)]
    exact ⟨by positivity,by unfold a;linarith⟩
  linarith only [longer_log ha he hu,mul_le_mul_of_nonneg_right hi
    (by linarith [log_half he hu] : 0 ≤ log (1/ε))]
end Sample
end Saddle.Hard
