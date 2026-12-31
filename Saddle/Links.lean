import Saddle.Blocks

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

def up (q : ℝ) (a : Bundle (m+1) n) (i : Fin (m+1)) : V n :=
  if h : i.val < m then J q m i.val • a ⟨i.val+1,by omega⟩ else 0
def down (q : ℝ) (a : Bundle (m+1) n) (i : Fin (m+1)) : V n :=
  if h : 0 < i.val then J q m (i.val-1) • a ⟨i.val-1,by omega⟩ else 0
def skewL (q : ℝ) (m n : ℕ) : Bundle (m+1) n →ₗ[ℝ] Bundle (m+1) n where
  toFun a := up q a - down q a
  map_add' a b := by
    funext i
    simp only [Pi.sub_apply,Pi.add_apply,up,down]
    split <;> split <;> simp only [smul_add,sub_zero] <;> abel
  map_smul' c a := by
    funext i
    simp only [Pi.sub_apply,Pi.smul_apply,RingHom.id_apply,smul_sub,up,down]
    split <;> split <;> simp [smul_comm c]

theorem up_cast (q : ℝ) (a : Bundle (m+1) n) (i : Fin m) :
    up q a i.castSucc = J q m i.val • a i.succ := by
  simp [up,i.isLt,Fin.succ]
theorem up_last (q : ℝ) (a : Bundle (m+1) n) : up q a (Fin.last m) = 0 := by
  simp [up]
theorem down_succ (q : ℝ) (a : Bundle (m+1) n) (i : Fin m) :
    down q a i.succ = J q m i.val • a i.castSucc := by
  simp [down];rfl
theorem down_zero (q : ℝ) (a : Bundle (m+1) n) : down q a 0 = 0 := by
  simp [down]

theorem links_adj (q : ℝ) (a b : Bundle (m+1) n) :
    ∑ i, ⟪up q a i,b i⟫ = ∑ i, ⟪down q b i,a i⟫ := by
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ (fun i ↦ ⟪down q b i,a i⟫)]
  simp only [up_last,down_zero,inner_zero_left,zero_add,add_zero,up_cast,down_succ,
    real_inner_smul_left]
  exact sum_congr rfl fun _ _ ↦ congrArg (_ * ·) (real_inner_comm _ _)

theorem links_skew (q : ℝ) (a b : Bundle (m+1) n) :
    ∑ i, ⟪skewL q m n a i,b i⟫ = -∑ i, ⟪skewL q m n b i,a i⟫ := by
  change ∑ i, ⟪up q a i - down q a i,b i⟫ = -∑ i, ⟪up q b i - down q b i,a i⟫
  simp only [inner_sub_left,sum_sub_distrib,links_adj]
  ring

theorem link_sq (hq : 0 < q) (hl : q < 1) (m j : ℕ) (u : V n) :
    ‖J q m j • u‖^2 ≤ (q/(1-q^2))^2 * ‖u‖^2 := by
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (edge_bounds hq hl m j).1 (edge_bounds hq hl m j).2.1 2) (sq_nonneg _)

theorem up_sq (hq : 0 < q) (hl : q < 1) (a : Bundle (m+1) n) :
    ∑ i, ‖up q a i‖^2 ≤ (q/(1-q^2))^2 * ∑ i, ‖a i‖^2 := by
  rw [Fin.sum_univ_castSucc,up_last,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
  rw [Fin.sum_univ_succ (fun i ↦ ‖a i‖^2),mul_add,mul_sum]
  apply le_add_of_nonneg_of_le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  apply sum_le_sum
  intro i _
  rw [up_cast]
  exact link_sq hq hl _ _ _

theorem down_sq (hq : 0 < q) (hl : q < 1) (a : Bundle (m+1) n) :
    ∑ i, ‖down q a i‖^2 ≤ (q/(1-q^2))^2 * ∑ i, ‖a i‖^2 := by
  rw [Fin.sum_univ_succ,down_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
  rw [Fin.sum_univ_castSucc (fun i ↦ ‖a i‖^2),mul_add,mul_sum]
  apply le_add_of_le_of_nonneg _ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  apply sum_le_sum
  intro i _
  rw [down_succ]
  exact link_sq hq hl _ _ _
end Saddle.Hard.Rotation

