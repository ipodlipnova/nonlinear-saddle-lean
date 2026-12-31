import Saddle.Pick

noncomputable section
namespace Saddle.Hard.Rotation
open Real MeasureTheory Topology Filter
open scoped ENNReal RealInnerProductSpace
variable {n m k d : ℕ} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
open Finset Submodule
variable {v : Fin d → V n} {u w : V n}

variable {D : X → Fin d → V n} {U W : X → V n}
theorem meas_prepend (hu : Measurable U) (hv : Measurable D) :
    Measurable (fun x ↦ prepend (U x) (D x)) := by
  apply measurable_pi_lambda
  intro i
  cases i using Fin.cases with
  | zero => simpa [prepend] using hu
  | succ i => simpa [prepend,Function.comp_def] using (measurable_pi_apply i).comp hv

theorem scalar (hu : Measurable U) (hw : Measurable W) :
    Measurable (fun x ↦ ⟪U x,W x⟫) := by
  have hc : Continuous (fun z : V n × V n ↦ ⟪z.1,z.2⟫) := by fun_prop
  exact hc.measurable.comp (hu.prodMk hw)

theorem meas_rest (hv : Measurable D) (hu : Measurable U) :
    Measurable (fun x ↦ rest (D x) (U x)) := by
  unfold rest parallel
  refine hu.sub (Finset.measurable_fun_sum _ (fun i _ ↦ ?_))
  have hi := (measurable_pi_apply i).comp hv
  exact (scalar hi hu).smul hi

theorem meas_res (hv : Measurable D) (hw : Measurable W) (hu : Measurable U) :
    Measurable (fun x ↦ residual (D x) (W x) (U x)) := by
  have h := meas_rest hv hw
  have h' := meas_rest hv hu
  exact h'.sub (((scalar h h').div (h.norm.pow_const 2)).smul h)

theorem meas_nz {f : X → Fin n → V n} (h : ∀ i, Measurable (fun x ↦ f x i))
    (l : List (Fin n)) : Measurable (fun x ↦ chooseNZ (f x) l) := by
  induction l with
  | nil => exact measurable_const
  | cons i l ih =>
    simp only [chooseNZ]
    exact Measurable.ite (measurableSet_eq_fun (h i) measurable_const) ih (h i)

theorem meas_dir (hv : Measurable D) (hw : Measurable W) (hu : Measurable U) :
    Measurable (fun x ↦ chooseDir (D x) (W x) (U x)) := by
  have hr := meas_res hv hw hu
  have hh : Measurable (fun x ↦ fresh (D x) (W x) (U x)) := by
    unfold fresh
    refine Measurable.ite (measurableSet_eq_fun hr measurable_const) ?_ hr
    exact meas_nz (fun _ ↦ meas_res hv hw measurable_const) _
  exact hh.norm.inv.smul hh

theorem more (n d k : ℕ) (hn : d+k+1 ≤ n) :
    ∃ b : (Fin d → V n) → V n → Fin k → V n,
      Measurable (fun z : (Fin d → V n) × V n ↦ b z.1 z.2) ∧
      ∀ v w, Orthonormal ℝ v → Orthonormal ℝ (b v w) ∧
        ∀ j, (∀ i, ⟪v i,b v w j⟫ = 0) ∧ ⟪w,b v w j⟫ = 0 := by
  induction k generalizing d with
  | zero =>
    exact ⟨fun _ _ _ ↦ 0,measurable_const,fun _ _ _ ↦
      ⟨orthonormal_iff_ite.mpr (fun i ↦ Fin.elim0 i),fun i ↦ Fin.elim0 i⟩⟩
  | succ k ih =>
    obtain ⟨b,hb,h⟩ := ih (d+1) (by omega)
    let r := fun (v : Fin d → V n) w ↦ chooseDir v w (0:V n)
    refine ⟨fun v w ↦ prepend (r v w) (b (prepend (r v w) v) w),?_,?_⟩
    · have h' : Measurable (fun z : (Fin d → V n) × V n ↦ r z.1 z.2) :=
        meas_dir measurable_fst measurable_snd measurable_const
      exact meas_prepend h' (hb.comp ((meas_prepend h' measurable_fst).prodMk measurable_snd))
    intro v w hv
    obtain ⟨hu,hr,hw⟩ := dir_ok (by omega : d+1 < n) hv w 0
    obtain ⟨he,hj⟩ := h _ w (ortho_more hv hu hr)
    constructor
    · apply ortho_more he hu
      intro i;rw [real_inner_comm];exact (hj i).1 0
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨hr,hw⟩
    | succ j => exact ⟨fun i ↦ (hj j).1 i.succ,(hj j).2⟩

end Saddle.Hard.Rotation
