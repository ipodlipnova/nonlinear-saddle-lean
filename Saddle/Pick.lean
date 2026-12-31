import Saddle.ResidualSpace

noncomputable section
namespace Saddle.Hard.Rotation
open Real MeasureTheory Topology Filter
open scoped ENNReal RealInnerProductSpace
variable {n m k d : ℕ} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
open Finset Submodule
variable {v : Fin d → V n} {u w : V n}

def chooseNZ (f : Fin n → V n) : List (Fin n) → V n
  | [] => 0
  | i::l => if f i = 0 then chooseNZ f l else f i

theorem choose_spec (f : Fin n → V n) (l : List (Fin n)) :
    (chooseNZ f l = 0 → ∀ i ∈ l, f i = 0) ∧ (chooseNZ f l ≠ 0 → ∃ i, chooseNZ f l = f i) := by
  induction l with
  | nil => simp [chooseNZ]
  | cons i l ih =>
    rw [chooseNZ]
    split
    next hi =>
      refine ⟨?_,ih.2⟩
      intro h j hj
      rcases List.mem_cons.mp hj with rfl|hs
      · exact hi
      · exact ih.1 h j hs
    next hi => exact ⟨fun h ↦ (hi h).elim,fun _ ↦ ⟨i,rfl⟩⟩

def fresh (v : Fin d → V n) (w u : V n) : V n :=
  if residual v w u = 0 then chooseNZ
    (fun i ↦ residual v w ((EuclideanSpace.basisFun (Fin n) ℝ) i)) univ.toList
  else residual v w u

def chooseDir (v : Fin d → V n) (w u : V n) : V n :=
  ‖fresh v w u‖⁻¹ • fresh v w u

theorem fresh_ok (hd : d+1 < n) (v : Fin d → V n) (w u : V n) :
    fresh v w u ≠ 0 ∧ ∃ y, fresh v w u = residual v w y := by
  unfold fresh;split
  next =>
    let f := fun i ↦ residual v w ((EuclideanSpace.basisFun (Fin n) ℝ) i)
    have h := choose_spec f univ.toList
    obtain ⟨i,hi⟩ := outside hd v w
    have hn : chooseNZ f univ.toList ≠ 0 := fun h' ↦ hi (h.1 h' i (by simp))
    obtain ⟨j,hj⟩ := h.2 hn
    exact ⟨hn,_,hj⟩
  next h => exact ⟨h,u,rfl⟩

theorem dir_ok (hd : d+1 < n) (hv : Orthonormal ℝ v) (w u : V n) :
    ‖chooseDir v w u‖ = 1 ∧ (∀ i, ⟪v i,chooseDir v w u⟫ = 0) ∧
      ⟪w,chooseDir v w u⟫ = 0 := by
  obtain ⟨hn,y,hy⟩ := fresh_ok hd v w u
  unfold chooseDir
  refine ⟨?_,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  · intro i;rw [real_inner_smul_right,hy,residual_old hv,mul_zero]
  · rw [real_inner_smul_right,hy,residual_extra hv,mul_zero]

theorem dir_keeps (g : Rot n) (h : ∀ i, g (v i) = v i) (hw : g w = w)
    (hu : g (chooseDir v w u) = chooseDir v w u) : g u = u := by
  have hp (x : V n) : g (parallel v x) = parallel v x := by simp [parallel,map_sum,h]
  have hr : g (rest v w) = rest v w := by rw [rest,map_sub,hw,hp]
  have he : g (residual v w u) = residual v w u := by
    by_cases hz : residual v w u = 0
    · rw [hz,map_zero]
    simp only [chooseDir,fresh,if_neg hz,map_smul] at hu
    exact smul_right_injective (V n) (inv_ne_zero (norm_ne_zero_iff.mpr hz)) hu
  rw [residual,map_sub,map_smul,hr,rest,map_sub,hp] at he
  exact sub_left_inj.mp (sub_left_inj.mp he)

end Saddle.Hard.Rotation
