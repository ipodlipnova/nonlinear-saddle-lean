import Saddle.Witness

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Quad
open Saddle.Quadratic Saddle.Oracle Saddle.Resisting
variable {m : ℕ}

/-! Both tridiagonal families, with common row and energy formulas. -/
structure Coeff (m : ℕ) where
  l : ℝ
  d : ℕ → ℝ
  j : ℕ → ℝ
  endD : d m = 0
  endJ : j m = 0

abbrev X (m : ℕ) := V (m+1)
def dd (x : X m) (i : ℕ) := entry x i-entry x (i+1)
def part (W : Coeff m) (x : X m) :=
  1/2*‖x‖^2 - W.l*entry x 0 + ∑ i ∈ range m, W.d i / 2 * dd x i ^2
def cross (W : Coeff m) (x y : X m) :=
  ∑ i ∈ range m, W.j i*(entry x i * entry y (i+1) - entry x (i+1) * entry y i)
def Q (W Z : Coeff m) (x y : X m) := part W x - part Z y + cross W x y
def flank (W : Coeff m) (x y : X m) (i : ℕ) :=
  W.d i*dd x i + W.j i*entry y (i+1)
def back (W : Coeff m) (x y : X m) (i : ℕ) :=
  W.d i*dd x i + W.j i*entry y i
def row (W : Coeff m) (x y : X m) : ℕ → ℝ
  | 0 => entry x 0 + flank W x y 0 - W.l
  | i+1 => entry x (i+1) + flank W x y (i+1) - back W x y i
def gradQ (W : Coeff m) (x y : X m) : X m := WithLp.toLp 2 fun i ↦ row W x y i.val
def curv (W : Coeff m) (z : X m) := ‖z‖^2 + ∑ i ∈ range m, W.d i * dd z i^2

theorem ent (x z : X m) (t : ℝ) (i : ℕ) :
    entry (x + t • z) i = entry x i + t*entry z i := by
  unfold entry;split <;> simp
theorem ent_sub (x z : X m) (i : ℕ) :
    entry (x-z) i = entry x i-entry z i := by
  unfold entry;split <;> simp

theorem product (x z : X m) :
    ⟪x,z⟫ = ∑ i ∈ range (m+1), entry x i * entry z i := by
  rw [PiLp.inner_apply,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp [entry,i.isLt,mul_comm]

theorem pairing (W : Coeff m) (x y z : X m) :
    ⟪gradQ W x y,z⟫ = ⟪x,z⟫ - W.l * entry z 0 +
      (∑ i ∈ range m, W.d i * dd x i * dd z i) + cross W z y := by
  have he (i) (hi : i ∈ range (m+1)) :
      entry (gradQ W x y) i = row W x y i := by rw [entry,dif_pos (mem_range.mp hi)];rfl
  have ha (i : ℕ) : row W x y i * entry z i =
      entry x i * entry z i + flank W x y i * entry z i -
        (if i=0 then W.l * entry z 0 else back W x y (i-1)*entry z i) := by
    cases i <;> simp [row] <;> ring
  have hb : ∑ i ∈ range (m+1), (if i=0 then W.l * entry z 0
      else back W x y (i-1)*entry z i) =
      (∑ i ∈ range m, back W x y i * entry z (i+1)) + W.l*entry z 0 := by
    rw [sum_range_succ']; simp
  have hd : flank W x y m = 0 := by simp [flank,W.endD,W.endJ]
  have hi : ∑ i ∈ range m, flank W x y i * entry z i -
      ∑ i ∈ range m, back W x y i * entry z (i+1) =
      (∑ i ∈ range m, W.d i * dd x i * dd z i) + cross W z y := by
    rw [← sum_sub_distrib,cross,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold flank back dd;ring
  rw [product,product]
  rw [sum_congr rfl (fun i hi ↦ by rw [he i hi,ha i] :
    ∀ i ∈ range (m+1), entry (gradQ W x y) i*entry z i =
      entry x i * entry z i + flank W x y i * entry z i -
        (if i=0 then W.l * entry z 0 else back W x y (i-1)*entry z i))]
  rw [sum_sub_distrib,sum_add_distrib,hb,sum_range_succ (fun i ↦ flank W x y i * entry z i),
    hd,zero_mul,add_zero]
  linarith only [hi]

theorem norm_jet (x z : X m) :
    Jet (fun t : ℝ ↦ 1/2 * ‖x+t • z‖^2) ⟪x,z⟫ (‖z‖^2) := by
  have he (t : ℝ) : ‖x+t • z‖^2 = ‖x‖^2 + t*(2*⟪x,z⟫) + t^2*‖z‖^2 := by
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs];ring
  have ht : Jet (fun t : ℝ ↦ t) 1 0 := by simpa using Jet.affine 0 1
  have hh := ((Jet.affine (‖x‖^2) (2*⟪x,z⟫)).add
    (ht.sqr.mul (Jet.const (‖z‖^2)))).scale (1/2)
  simp only [he]
  convert! hh using 1 <;> ring

theorem Q_jet (W Z : Coeff m) (x y z : X m) :
    Jet (fun t : ℝ ↦ Q W Z (x+t • z) y) ⟪gradQ W x y,z⟫ (curv W z) := by
  have ha (i : ℕ) : Jet (fun t : ℝ ↦ entry (x+t • z) i) (entry z i) 0 := by
    simp only [ent]; exact Jet.affine _ _
  have hb (i : ℕ) : Jet (fun t : ℝ ↦ W.d i/2*dd (x+t • z) i^2)
      (W.d i*dd x i*dd z i) (W.d i*dd z i^2) := by
    have hh := ((ha i).sub (ha (i+1))).sqr.scale (W.d i/2)
    simp only [zero_smul,add_zero] at hh
    unfold dd;convert! hh using 1 <;> ring
  have hc (i : ℕ) : Jet (fun t : ℝ ↦ W.j i*(entry (x+t • z) i * entry y (i+1) -
      entry (x+t • z) (i+1) * entry y i))
      (W.j i*(entry z i * entry y (i+1)-entry z (i+1)*entry y i)) 0 := by
    simpa using (((ha i).mul (Jet.const (entry y (i+1)))).sub
      ((ha (i+1)).mul (Jet.const (entry y i)))).scale (W.j i)
  have hh := ((((norm_jet x z).sub ((ha 0).scale W.l)).add
    (Jet.sum (s := range m) (fun i _ ↦ hb i))).sub (Jet.const (part Z y))).add
      (Jet.sum (s := range m) (fun i _ ↦ hc i))
  rw [pairing]
  simpa only [mul_zero,sub_zero,sum_const_zero,add_zero] using! hh

end Quad
end Saddle.Hard
