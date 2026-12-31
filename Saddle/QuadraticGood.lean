import Saddle.QuadraticBound

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Quad
open Saddle.Quadratic Saddle.Oracle Saddle.Resisting
variable {m : ℕ}


section Smooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {x y : E → X m}
theorem sm_entry (hx : ContDiff ℝ n x) (i : ℕ) :
    ContDiff ℝ n (fun z ↦ entry (x z) i) := by
  by_cases hi : i < m+1
  · simp only [entry,dif_pos hi]
    exact (EuclideanSpace.proj (𝕜 := ℝ) ⟨i,hi⟩).contDiff.comp hx
  · simp only [entry,dif_neg hi]; exact contDiff_const

theorem sm_part (W : Coeff m) (hx : ContDiff ℝ n x) :
    ContDiff ℝ n (fun z ↦ part W (x z)) := by
  have hn : ContDiff ℝ n (fun z ↦ ‖x z‖^2) := by
    simp only [← energy]
    exact ContDiff.sum (fun i _ ↦ (sm_entry hx i).pow 2)
  exact ((contDiff_const.mul hn).sub (contDiff_const.mul (sm_entry hx 0))).add
    (ContDiff.sum (fun i _ ↦ contDiff_const.mul (((sm_entry hx i).sub (sm_entry hx (i+1))).pow 2)))

theorem sm_Q (W Z : Coeff m) (hx : ContDiff ℝ n x) (hy : ContDiff ℝ n y) :
    ContDiff ℝ n (fun z ↦ Q W Z (x z) (y z)) := by
  refine ((sm_part W hx).sub (sm_part Z hy)).add (ContDiff.sum fun i _ ↦ contDiff_const.mul ?_)
  exact ((sm_entry hx i).mul (sm_entry hy (i+1))).sub
    ((sm_entry hx (i+1)).mul (sm_entry hy i))
end Smooth

theorem signed (W Z : Coeff m) (y x : X m) :
    HasGradientAt (fun a ↦ Q W Z a y) (gradQ W x y) x := by
  let f := fun a ↦ Q W Z a y
  have hg (a) : HasGradientAt f (gradient f a) a :=
    ((sm_Q (n := 1) W Z contDiff_id contDiff_const).differentiable (by simp) a).hasGradientAt
  have he : gradient f x = gradQ W x y := by
    apply ext_inner_right ℝ
    intro z
    have ht := line_derivative hg x z 0
    simp only [zero_smul,add_zero] at ht
    exact ht.unique (Q_jet W Z x y z).first
  rw [← he];exact hg x

theorem section_ok {W : Coeff m} (Z : Coeff m) {D B : ℝ}
    (hd : ∀ i, 0 ≤ W.d i ∧ W.d i ≤ D) (hj : ∀ i, |W.j i| ≤ B) :
    SectionOK (1+4*D) (2*B) (Q W Z) (gradQ W) := by
  refine ⟨signed W Z,fun y ↦ line_models (signed W Z y) ?_,lipschitz hj⟩
  intro x z
  exact ⟨_,_,Q_jet W Z x y z,loss hd z⟩

theorem good {W Z : Coeff m} {D A B : ℝ} (he : Z.j = W.j)
    (hd : ∀ i, 0 ≤ W.d i ∧ W.d i ≤ D) (ha : ∀ i, 0 ≤ Z.d i ∧ Z.d i ≤ A)
    (hj : ∀ i, |W.j i| ≤ B) :
    Good (1+4*D) (1+4*A) (2*B) (Q W Z) (gradQ W) (gradQ Z) := by
  have hs : (fun y x ↦ -Q W Z x y) = Q Z W := by
    funext y x
    have hh : cross Z y x = -cross W x y := by
      rw [cross,cross,← sum_neg_distrib,he]
      apply sum_congr rfl
      intro i _;ring
    unfold Q;rw [hh];ring
  refine ⟨fun n ↦ sm_Q W Z contDiff_fst contDiff_snd,section_ok _ hd hj,?_⟩
  rw [hs];exact section_ok _ ha (he.symm ▸ hj)

def skew (q : ℝ) (m : ℕ) : Coeff m :=
  ⟨1+q*J q m 0,fun _ ↦ 0,J q m,rfl,(terminal q m).1⟩
def diag (q : ℝ) (m : ℕ) : Coeff m :=
  ⟨∑ j ∈ range (m+1),q^j,u q m,fun _ ↦ 0,(terminal q m).2,rfl⟩
def base (m : ℕ) : Coeff m := ⟨0,fun _ ↦ 0,fun _ ↦ 0,rfl,rfl⟩

theorem skew_eq (q : ℝ) (m : ℕ) :
    op (gradQ (skew q m)) (gradQ (skew q m)) = skewField q m := by
  have he (x y : X m) (i : Fin (m+1)) : gradQ (skew q m) x y i = skewRow q m x y i.val := by
    change row (skew q m) x y i.val = _
    generalize i.val=j
    cases j <;> simp [row,flank,back,skew,skewRow]; ring
  funext z
  exact same_pair (PiLp.ext fun i ↦ he z.fst z.snd i) (PiLp.ext fun i ↦ he z.snd z.fst i)

theorem diag_eq (q : ℝ) (m : ℕ) :
    op (gradQ (diag q m)) (gradQ (base m)) = diffField q m := by
  funext z;apply same_pair <;> apply PiLp.ext <;> intro i
  · change row (diag q m) z.fst z.snd i.val = diffRow q m z.fst i.val
    generalize i.val=j
    cases j <;> simp [row,flank,back,diag,diffRow,dd]; ring
  · change row (base m) z.snd z.fst i.val = z.snd i
    suffices ∀ j, row (base m) z.snd z.fst j = entry z.snd j by
      rw [this,entry,dif_pos i.isLt]
    intro j;cases j <;> simp [row,base,flank,back]
end Quad
end Saddle.Hard
