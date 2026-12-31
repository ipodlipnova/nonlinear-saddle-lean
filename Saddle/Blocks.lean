import Saddle.Transcript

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

def rows (m n : ℕ) : V (m*n) ≃ₗ[ℝ] Bundle m n where
  toFun z i := WithLp.toLp 2 (fun j ↦ z (finProdFinEquiv (i,j)))
  invFun a := WithLp.toLp 2 (fun l ↦ a (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2)
  left_inv z := by
    ext j
    exact congrArg (fun l ↦ z l) (finProdFinEquiv.apply_symm_apply j)
  right_inv a := by
    ext i j
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rows_inner (a b : V (m*n)) :
    ⟪a,b⟫ = ∑ i, ⟪rows m n a i,rows m n b i⟫ := by
  rw [PiLp.inner_apply,← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  simp only [PiLp.inner_apply]
  rfl

theorem rows_meas : Measurable (rows m n) :=
  (rows m n).toLinearMap.continuous_of_finiteDimensional.measurable

def parts (x : GroupR m n) : V (m*n) ≃ₗ[ℝ] Bundle m n where
  toFun z := move x⁻¹ (rows m n z)
  invFun a := (rows m n).symm (move x a)
  left_inv z := by dsimp only; rw [← move_mul,mul_inv_cancel,move_one,LinearEquiv.symm_apply_apply]
  right_inv a := by dsimp only; rw [LinearEquiv.apply_symm_apply,move_inv]
  map_add' a b := by ext i : 1;simp [move]
  map_smul' c a := by ext i : 1;simp [move]

theorem parts_meas {x : X → GroupR m n} {a : X → V (m*n)} (hx : Measurable x)
    (ha : Measurable a) : Measurable (fun y ↦ parts (x y) (a y)) :=
  move_meas hx.inv (rows_meas.comp ha)

theorem join_meas {x : X → GroupR m n} {a : X → Bundle m n} (hx : Measurable x)
    (ha : Measurable a) : Measurable (fun y ↦ (parts (x y)).symm (a y)) :=
  (rows m n).symm.toLinearMap.continuous_of_finiteDimensional.measurable.comp (move_meas hx ha)

theorem parts_inner (x : GroupR m n) (a b : V (m*n)) :
    ⟪a,b⟫ = ∑ i, ⟪parts x a i,parts x b i⟫ := by
  rw [rows_inner]
  exact Finset.sum_congr rfl fun i _ ↦ ((x⁻¹ i).inner_map_map _ _).symm

theorem parts_norm (x : GroupR m n) (a : V (m*n)) :
    ‖a‖^2 = ∑ i, ‖parts x a i‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using parts_inner x a a

theorem join_norm (x : GroupR m n) (a : Bundle m n) :
    ‖(parts x).symm a‖^2 = ∑ i, ‖a i‖^2 := by
  rw [parts_norm x,LinearEquiv.apply_symm_apply]

theorem rows_join (x : GroupR m n) (a : Bundle m n) :
    rows m n ((parts x).symm a) = move x a :=
  (rows m n).apply_symm_apply _
end Saddle.Hard.Rotation

