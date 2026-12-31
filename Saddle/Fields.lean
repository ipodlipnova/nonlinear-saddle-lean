import Saddle.SmallCross

/-! The three components of a normalized saddle field meet the root-solver hypotheses. -/
noncomputable section
namespace Saddle.Oracle

open Saddle.Energy Saddle.Budgets Finset
open scoped RealInnerProductSpace

variable {Ω U X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {O : System Ω U} {K D R : Bill} {P Q M N c s t : ℝ}

def levels (P Q M N c : ℝ) : Id → ℝ := ![P,Q,max M N + c]
def fees (K D R : Bill) : Id → Bill := ![K,D,R]

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] in
theorem same_pair {z v : Pair X Y} (h : z.fst = v.fst) (g : z.snd = v.snd) : z = v :=
  WithLp.ofLp_injective 2 (Prod.ext h g)

namespace Link
variable (G : Link O X Y M N c R) (p : Term O X P K) (q : Term O Y Q D)

def components (w : Ω) : Id → Pair X Y → Pair X Y :=
  ![fun z ↦ pair ((p.fn w).grad z.fst) 0,
    fun z ↦ pair 0 ((q.fn w).grad z.snd),
    fun z ↦ pair (G.dx w z.fst z.snd) (G.dy w z.fst z.snd)]

theorem reads (i : Id) (z : Pair X Y) :
    Read O (fees K D R i) fun w ↦ G.components p q w i z := by
  fin_cases i
  · exact (p.read z.fst).map (fun x ↦ pair x 0)
  · exact (q.read z.snd).map (fun y ↦ pair 0 y)
  · exact G.read z.fst z.snd

theorem mono (w : Ω) : Residual.Mono (G.components p q w) := by
  intro i x y
  fin_cases i
  · change 0 ≤ ⟪(p.fn w).grad x.fst - (p.fn w).grad y.fst, x.fst-y.fst⟫ +
      ⟪(0:Y)-0, x.snd-y.snd⟫
    simpa using p.mono w x.fst y.fst
  · change 0 ≤ ⟪(0:X)-0, x.fst-y.fst⟫ +
      ⟪(q.fn w).grad x.snd - (q.fn w).grad y.snd, x.snd-y.snd⟫
    simpa using q.mono w x.snd y.snd
  · have h := Normalization.coupling_mono (G := G.val w) (gx := G.dx w)
      (gy := fun x y ↦ -G.dy w x y) (fun u v a ↦ ((G.left v).fn w).lower u a)
      (G.concave w) x.fst y.fst x.snd y.snd
    simp only [neg_neg] at h
    exact h

theorem mixed (w : Ω) (x u : X) (y v : Y) :
    ‖G.dx w x y - G.dx w u v‖ ≤ M*‖x-u‖ + c*‖y-v‖ := by
  exact (Residual.tri _ (G.dx w u y) _).trans
    (add_le_add ((G.left y).lip w x u) (G.crossX w u y v))

theorem lip (w : Ω) : Residual.Lip (G.components p q w) (levels P Q M N c) := by
  intro i x y
  rw [WithLp.prod_norm_eq_of_L2]
  fin_cases i
  · change Real.sqrt (‖(p.fn w).grad x.fst - (p.fn w).grad y.fst‖^2 + ‖(0:Y)-0‖^2) ≤
      P * ‖x-y‖
    simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, Real.sqrt_sq (norm_nonneg _)]
    exact (p.lip w _ _).trans (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le X (x-y)) p.pos)
  · change Real.sqrt (‖(0:X)-0‖^2 + ‖(q.fn w).grad x.snd - (q.fn w).grad y.snd‖^2) ≤
      Q * ‖x-y‖
    simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, Real.sqrt_sq (norm_nonneg _)]
    exact (q.lip w _ _).trans (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le X (x-y)) q.pos)
  · have hy : ∀ a b u v, ‖-G.dy w a b - -G.dy w u v‖ ≤ c*‖a-u‖ + N*‖b-v‖ := by
      intro a b u v
      rw [neg_sub_neg, norm_sub_rev, add_comm]
      exact G.swap.mixed w b v a u
    have h := Normalization.coupling_lipschitz (G.left 0).pos G.pos
      (fun a b u v ↦ G.mixed w a u b v) hy x.fst y.fst x.snd y.snd
    simp only [neg_neg] at h
    rw [WithLp.prod_norm_eq_of_L2 (x-y)]
    exact h

theorem op_eq (w : Ω) (m : ℝ) (δ : Pair X Y) (S : Residual.Ids) (z : Pair X Y) :
    Residual.op (G.components p q w) m δ S z =
    pair (m • z.fst + δ.fst +
      (mask S 0 ((p.fn w).grad z.fst) + mask S 2 (G.dx w z.fst z.snd)))
      (m • z.snd + δ.snd +
      (mask S 1 ((q.fn w).grad z.snd) + mask S 2 (G.dy w z.fst z.snd))) := by
  rw [op_three]
  apply same_pair <;>
    simp [components, mask, pair, apply_ite (fun x : Pair X Y ↦ x.fst),
      apply_ite (fun x : Pair X Y ↦ x.snd)]

theorem shifted (w : Ω) (δ z : Pair X Y) :
    Residual.op (G.components p q w) 1 δ univ z = G.field p q w z + δ := by
  rw [op_eq]
  apply same_pair <;> simp [field, mask, pair] <;> abel

theorem root [CompleteSpace X] [CompleteSpace Y] (w : Ω) :
    ∃ r, G.field p q w r = 0 := by
  obtain ⟨r, hr⟩ := Residual.hasRoots _ _ (G.mono p q w) (G.lip p q w) 1 one_pos 0 univ
  rw [shifted, add_zero] at hr
  exact ⟨r,hr⟩

end Link
end Saddle.Oracle
