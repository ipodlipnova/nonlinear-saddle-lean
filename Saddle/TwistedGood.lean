import Saddle.Twisted

noncomputable section
namespace Saddle.Hard.Rotation
open Real MeasureTheory Topology Filter
open scoped ENNReal RealInnerProductSpace
variable {n m k d : ℕ} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
open Saddle.Hard.Sample.Frame
variable {e : V n} {t : ℕ} {v : GroupR m n → Fin d → V n}
variable {i : Fin m} {u : GroupR m n → V n}
open Saddle.Hard.Sample Saddle.Resisting Saddle.Oracle Saddle.Simulation
local instance (j : ℕ) : MeasurableSpace (Pt j) := borel (Pt j)
local instance (j : ℕ) : BorelSpace (Pt j) := ⟨rfl⟩
variable {D T : ℕ} {p : Rules D}
open Saddle.Quadratic Saddle.Energy Finset
variable {q c : ℝ} {B : Shape}

def payoffR (b : V D) (K : V D →L[ℝ] V D) (a y : V D) :=
  quad 1 a + ⟪K y - b,a⟫ + (⟪b,y⟫ - quad 1 y)
def fieldR (b : V D) (K : V D →L[ℝ] V D) (a y : V D) :=
  a + (K y - b)

theorem payoff_section (b : V D) (K : V D →L[ℝ] V D)
    (hn : ∀ a, ‖K a‖ ≤ c*‖a‖) : SectionOK 1 c (payoffR b K) (fieldR b K) := by
  constructor
  · intro y x
    have hx : HasGradientAt (quad 1) x x := by simpa using quad_grad 1 x
    rw [hasGradientAt_iff_hasFDerivAt,fieldR,map_add]
    exact (hx.hasFDerivAt.add (InnerProductSpace.toDual ℝ _ (K y-b)).hasFDerivAt).add_const _
  · intro y x z
    have he : payoffR b K x y + ⟪fieldR b K x y,z-x⟫ + 1/2*‖z-x‖^2 = payoffR b K z y := by
      unfold payoffR quad fieldR
      rw [inner_add_left,inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,
        norm_sub_rev z x,norm_sub_sq_real]
      ring
    exact ⟨le_of_eq he,le_of_eq he.symm⟩
  · intro x y z
    rw [fieldR,fieldR,add_sub_add_left_eq_sub,sub_sub_sub_cancel_right,← map_sub]
    exact hn _

theorem payoff_good (b : V D) (K : V D →L[ℝ] V D) (hn : ∀ a, ‖K a‖ ≤ c*‖a‖)
    (hs : ∀ a y, ⟪K a,y⟫ = -⟪K y,a⟫) :
    Good 1 1 c (payoffR b K) (fieldR b K) (fieldR b K) := by
  have he : (fun y x ↦ -payoffR b K x y) = payoffR b K := by
    funext y x
    unfold payoffR
    rw [inner_sub_left,inner_sub_left,hs y x];ring
  refine ⟨?_,payoff_section b K hn,by rw [he];exact payoff_section b K hn⟩
  intro l
  simp only [payoffR,quad,← real_inner_self_eq_norm_sq]
  exact ((contDiff_const.mul (contDiff_fst.inner ℝ contDiff_fst)).add
    (((K.contDiff.comp contDiff_snd).sub contDiff_const).inner ℝ contDiff_fst)).add
      ((contDiff_const.inner ℝ contDiff_snd).sub (contDiff_const.mul (contDiff_snd.inner ℝ contDiff_snd)))

theorem normalized (B : Shape) (hq : 0 < q) (hl : q < 1)
    (hc : 2*q/(1-q^2) = zval B) (e : V n) (x : GroupR (m+1) n) :
    Good ((tight B).Lx/(tight B).μx) ((tight B).Ly/(tight B).μy)
      ((tight B).Lxy/√((tight B).μx*(tight B).μy))
      (payoffR (forcing q e x) (coupling q x)) (fieldR (forcing q e x) (coupling q x))
      (fieldR (forcing q e x) (coupling q x)) := by
  change Good (B.μx/B.μx) (B.μy/B.μy) (zval B) _ _ _
  rw [div_self B.hx.ne',div_self B.hy.ne']
  exact payoff_good _ _ (coupling_norm hq hl hc x) (coupling_skew q x)

def taskR (B : Shape) (hq : 0 < q) (hl : q < 1)
    (hc : 2*q/(1-q^2) = zval B) (e : V n) (x : GroupR (m+1) n) :
    Full (V ((m+1)*n)) (V ((m+1)*n)) (tight B) :=
  (normalized B hq hl hc e x).realize (identityBases _)

def centerR (B : Shape) (q : ℝ) (e : V n) (x : GroupR (m+1) n) : Pt ((m+1)*n) :=
  fromScaled (tight B).params (pair (peak q e x) (peak q e x))

theorem saddleR (B : Shape) (hq : 0 < q) (hl : q < 1)
    (hc : 2*q/(1-q^2) = zval B) (e : V n) (x : GroupR (m+1) n) :
    SaddleAt (taskR B hq hl hc e x).F (centerR B q e x) := by
  have he : fieldR (forcing q e x) (coupling q x) (peak q e x) (peak q e x) = 0 := by
    rw [fieldR,← add_sub_assoc,peak_eq hq hl,sub_self]
  have h := good_saddle (normalized B hq hl hc e x) (identityBases _)
    (pair (peak q e x) (peak q e x)) (same_pair he he)
  exact h.unique.1
end Saddle.Hard.Rotation

