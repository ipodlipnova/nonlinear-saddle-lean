import Saddle.Solo

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

open Saddle.Oracle Saddle.Resisting Saddle.Normalization
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {B : Shape} {μ ν L H : ℝ} {F : E → E → ℝ} {g h : E → E → E}

namespace Axis
open Saddle.Energy
variable {A : Params}

structure Port (E : Type) where
  i : Id
  pre : Point E → Point E
  post : Point E → Point E
  free : Id → Point E → Point E

variable (P : Port E)
def Port.route : Tree E → Tree E
  | .done z => .done (P.pre z)
  | .ask i z next =>
    if i = P.i then .ask 2 (P.pre z) (fun t ↦ route (next (P.post t)))
    else route (next (P.free i z))

def Port.answer (w : Full E E B) : Reply (Point E) :=
  fun i z ↦ if i = P.i then P.post (w.reply (P.pre z)) else P.free i z

theorem Port.equal (w : Full E E B) (p : Tree E) :
    (P.route p).run (fun _ ↦ w.reply) = P.pre (p.run (P.answer w)) ∧
    (P.route p).total w.reply = p.count (P.answer w) P.i := by
  induction p with
  | done => exact ⟨rfl,rfl⟩
  | ask i z next ih =>
    by_cases h : i = P.i
    · subst i
      rw [route,if_pos rfl,Plan.run,Plan.total,Plan.run,Plan.count,if_pos rfl,answer]
      simp only [↓reduceIte]
      have hp := ih (P.post (w.reply (P.pre z)))
      exact ⟨hp.1, congrArg (1 + ·) hp.2⟩
    · rw [route,if_neg h,Plan.run,Plan.count,if_neg (Ne.symm h),zero_add,
        show P.answer w i z = P.free i z by rw [answer,if_neg h]]
      exact ih _

theorem forced (B : Shape) :
    ∃ d : ℕ, ∀ P : Port (V d), ∀ p : Tree (V d),
    ∃ (w : Full (V d) (V d) B) (r : Point (V d)), r.snd = 0 ∧ SaddleAt w.F r ∧
      (distance B.params (P.pre (p.run (P.answer w))) r ≤ 1/2 * distance B.params 0 r →
       √(B.Lx/B.μx) ≤ 64*(p.count (P.answer w) P.i : ℝ)) := by
  obtain ⟨T,hw,ht⟩ := half ((one_le_div B.hx).mpr B.hLx)
  obtain ⟨d,hd⟩ := hard (B:=B) hw
  refine ⟨d,?_⟩
  intro P p
  let q := P.route p
  obtain ⟨w,r,h0,hr,hf⟩ := hd (nextQuery ∘ resume q) (result ∘ resume q)
  refine ⟨w,r,h0,hr.unique.1,?_⟩
  intro hu
  rw [← (P.equal w p).1] at hu
  have hc : T+1 ≤ q.total w.reply := by
    by_contra! h'
    rw [saved q w (by omega : q.total w.reply ≤ T)] at hf
    exact (not_lt_of_ge hu) hf
  unfold q at hc
  rw [(P.equal w p).2] at hc
  exact ht.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by norm_num))

def silent (A : Params) (f g : E → ℝ) (df dg : E → E)
    (hf : ∀ x, HasGradientAt f (df x) x) (hg : ∀ x, HasGradientAt g (dg x) x)
    (sf : StrongConvexOn Set.univ A.μx f) (sg : StrongConvexOn Set.univ A.μy g)
    (lf : ∀ x y, ‖df x-df y‖ ≤ A.Lf*‖x-y‖) (lg : ∀ x y, ‖dg x-dg y‖ ≤ A.Lg*‖x-y‖) :
    Instance E E A where
  f := f
  g := g
  G := fun _ _ ↦ 0
  df := df
  dg := dg
  gx := fun _ _ ↦ 0
  gy := fun _ _ ↦ 0
  grad_f := hf
  grad_g := hg
  grad_x _ x := by rw [hasGradientAt_iff_hasFDerivAt,map_zero]; exact hasFDerivAt_const _ _
  grad_y _ x := by rw [hasGradientAt_iff_hasFDerivAt,map_zero]; exact hasFDerivAt_const _ _
  sc_f := sf
  sc_g := sg
  cv_x _ := convexOn_const _ convex_univ
  cv_y _ := convexOn_const _ convex_univ
  lip_f := lf
  lip_g := lg
  lip_x _ _ _ _ := by
    rw [sub_self,norm_zero]
    exact add_nonneg (mul_nonneg A.hxx (norm_nonneg _)) (mul_nonneg A.hxy (norm_nonneg _))
  lip_y _ _ _ _ := by
    rw [sub_self,norm_zero]
    exact add_nonneg (mul_nonneg A.hxy (norm_nonneg _)) (mul_nonneg A.hyy (norm_nonneg _))

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
theorem quad_min {m : ℝ} (hm : 0 < m) (x : E) : quad m (0:E) ≤ quad m x := by
  simp [quad]
  positivity

end Axis
end Saddle.Hard
