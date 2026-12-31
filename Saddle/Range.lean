import Saddle.RandomComponents

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

variable {a b c δ M A H : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F G : E → ℝ}

def lax (B : Shape) (t : ℝ) (ht : 0 ≤ t) : Shape :=
  ⟨B.μx,B.μy,B.Lx,B.Ly,t,B.hx,B.hy,B.hLx,B.hLy,ht⟩

def loosen_xy {B : Shape} {t : ℝ} {ht : 0 ≤ t} (hx : t ≤ B.Lxy)
    (w : Full (V d) (V d) (lax B t ht)) : Full (V d) (V d) B where
  F := w.F
  gx := w.gx
  gy := w.gy
  grad_x := w.grad_x
  grad_y := w.grad_y
  sc_x := w.sc_x
  sc_y := w.sc_y
  lip_x x y u v := (w.lip_x x y u v).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))
  lip_y x y u v := (w.lip_y x y u v).trans
    (add_le_add (mul_le_mul_of_nonneg_right hx (norm_nonneg _)) le_rfl)

def expand {B : Shape} {t : ℝ} {ht : 0 ≤ t} (hx : t ≤ B.Lxy)
    (D : Distribution d T (lax B t ht) ε) : Distribution d T B ε where
  w u := loosen_xy hx (D.w u)
  r := D.r
  saddle := D.saddle
  smooth := D.smooth
  pos := D.pos
  failure ask out := by
    have he (u) (k) : observations (loosen_xy hx (D.w u)) ask k = observations (D.w u) ask k := by
      induction k with
      | zero => rfl
      | succ k ih => rw [observations,observations,ih];rfl
    simp only [he]
    exact D.failure ask out

def xval (B : Shape) := B.Lx/B.μx
def yval (B : Shape) := B.Ly/B.μy
def zval (B : Shape) := B.Lxy/√(B.μx*B.μy)
def scaleD (B : Shape) := max (xval B) (yval B)

theorem basic (B : Shape) :
    1 ≤ xval B ∧ 1 ≤ yval B ∧ 0 ≤ zval B ∧ 1 ≤ scaleD B ∧
    √(xval B*yval B) ≤ scaleD B := by
  have ha : 1 ≤ xval B := (one_le_div B.hx).mpr B.hLx
  have hb : 1 ≤ yval B := (one_le_div B.hy).mpr B.hLy
  have hd : 1 ≤ scaleD B := ha.trans (le_max_left _ _)
  refine ⟨ha,hb,div_nonneg B.hxy (sqrt_nonneg _),hd,?_⟩
  apply sqrt_le_iff.mpr
  rw [sq]
  exact ⟨by linarith,mul_le_mul (le_max_left _ _) (le_max_right _ _)
    (by linarith) (by linarith)⟩

theorem random_diag (B : Shape) (he : 0 < ε) (hu : ε ≤ 1/2) (hc : zval B ≤ scaleD B) :
    ∃ T d : ℕ, √(scaleD B) * multiplier B ε ≤ 512*((T:ℝ)+1) ∧ Nonempty (Distribution d T B ε) := by
  have hh : multiplier B ε = if 4 ≤ scaleD B then 2*log (1/ε) else 1 := by
    unfold multiplier factor
    change (if 4 ≤ max (scaleD B) (zval B) then _ else _) = _
    rw [max_eq_left hc]
  rw [hh]
  unfold scaleD
  rcases le_total (yval B) (xval B) with h|h
  · obtain ⟨t,d,D,_,hb⟩ := random_first B he hu
    rw [max_eq_left h];exact ⟨_,_,hb,⟨D⟩⟩
  · obtain ⟨t,d,D,_,hb⟩ := random_second B he hu
    rw [max_eq_right h];exact ⟨_,_,hb,⟨D⟩⟩

theorem charged (B : Shape) (he : 0 < ε) (hu : ε ≤ 1/2)
    (hc : zval B ≤ scaleD B) {L : ℝ} (hl : 0 ≤ L)
    (h : Full.complexity B ≤ L * √(scaleD B)) :
    ∃ T d : ℕ, Full.complexity B*multiplier B ε ≤ L*512*((T:ℝ)+1) ∧
      Nonempty (Distribution d T B ε) := by
  obtain ⟨t,d,ht,hd⟩ := random_diag B he hu hc
  have hf : 0 ≤ multiplier B ε := zero_le_one.trans (factor_bounds _ _ _ he hu).1
  refine ⟨t,d,(mul_le_mul_of_nonneg_right h hf).trans ?_,hd⟩
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left ht hl

theorem comparison (B : Shape) (hc : zval B ≤ √(xval B*yval B))
    {L : ℝ} (hL : 1 ≤ L) (h : zval B*√(xval B*yval B) ≤ L^2*scaleD B) :
    Full.complexity B ≤ (2*L)*√(scaleD B) := by
  obtain ⟨ha,hb,hc',hd,_⟩ := basic B
  have hl : 0 < L := by linarith
  apply sqrt_le_iff.mpr
  rw [mul_pow,sq_sqrt (by linarith : 0 ≤ scaleD B)]
  refine ⟨by positivity,?_⟩
  change xval B+yval B+zval B*√(xval B*yval B)+zval B^2 ≤ _
  linarith only [h,show xval B ≤ scaleD B from le_max_left _ _,show yval B ≤ scaleD B from le_max_right _ _,
    mul_le_mul_of_nonneg_left hc hc',mul_le_mul_of_nonneg_right
      (show 1 ≤ L^2 by nlinarith) (show 0 ≤ scaleD B by linarith)]
end Sample
end Saddle.Hard
