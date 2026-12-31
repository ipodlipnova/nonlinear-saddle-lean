import Saddle.PickMeas
import Saddle.FrameReduction

noncomputable section
namespace Saddle.Hard.Rotation
open Real MeasureTheory Topology Filter
open scoped ENNReal RealInnerProductSpace
variable {n m k d : ℕ} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
open Saddle.Hard.Sample.Frame
variable {e : V n} {t : ℕ} {v : GroupR m n → Fin d → V n}
variable {i : Fin m} {u : GroupR m n → V n}

def part (t : ℕ) (e : V n) (i : Fin m) : V n := if i.val < t then e else 0
def images (v : GroupR m n → Fin d → V n) (i : Fin m) (x : GroupR m n) : Fin d → V n :=
  fun j ↦ x i (v x j)
def extra (t : ℕ) (e : V n) (i : Fin m) (x : GroupR m n) := x i (part t e i)
def recAt (t : ℕ) (e : V n) (v : GroupR m n → Fin d → V n)
    (x g : GroupR m n) :=
  ∀ i, (∀ j, g i (images v i x j) = images v i x j) ∧ g i (extra t e i x) = extra t e i x

structure State (m n k d t : ℕ) (e : V n) (v : GroupR m n → Fin d → V n) : Prop where
  ready : Ready (recAt t e v)
  known : Known (recAt t e v) v
  meas : Measurable v
  copies : Copies (haar (GroupR m n)) k e v

theorem init (m k : ℕ) (he : ‖e‖ = 1) :
    State m n k 0 0 e (fun _ _ ↦ 0) := by
  let v : GroupR m n → Fin 0 → V n := fun _ _ ↦ 0
  have hh : recAt 0 e v = fun _ _ ↦ True := by
    funext x g;simp [recAt,extra,part]
  refine ⟨?_,fun _ _ _ ↦ rfl,measurable_const,he,?_,?_,?_⟩
  · rw [show recAt 0 e (fun _ _ ↦ 0 : GroupR m n → Fin 0 → V n) = _ from hh];exact start
  · intro x;exact orthonormal_iff_ite.mpr fun i ↦ Fin.elim0 i
  · intro i;exact Fin.elim0 i
  · intro i;exact Fin.elim0 i

variable (S : State m n k d t e v)
include S
theorem State.img_meas (i : Fin m) : Measurable (images v i) :=
  measurable_pi_lambda _ fun j ↦ act (measurable_pi_apply i) ((measurable_pi_apply j).comp S.meas)

theorem State.img_known (i : Fin m) : Known (recAt t e v) (images v i) := by
  intro x g hg
  funext j
  unfold images
  rw [S.known _ _ hg]
  exact (hg i).1 j

theorem State.img_ortho (i : Fin m) (x : GroupR m n) : Orthonormal ℝ (images v i x) := by
  apply orthonormal_iff_ite.mpr
  intro j l
  unfold images;rw [(x i).inner_map_map,orthonormal_iff_ite.mp (S.copies.frame x)]

omit S in
theorem extra_meas (t : ℕ) (e : V n) (i : Fin m) :
    Measurable (extra t e (n:=n) i) := act (measurable_pi_apply i) measurable_const

omit S in
theorem extra_known (t : ℕ) (e : V n) (i : Fin m) :
    Known (recAt t e v) (extra t e i) := fun _ _ h ↦ (h i).2

def shift (v : GroupR m n → Fin d → V n) (i : Fin m)
    (u : GroupR m n → V n) (t : ℕ) (e : V n) (x : GroupR m n) :=
  chooseDir (images v i x) (extra t e i x) (u x)

theorem State.shift_meas (i : Fin m) (hu : Measurable u) : Measurable (shift v i u t e) :=
  meas_dir (S.img_meas i) (extra_meas t e i) hu

theorem State.shift_known (i : Fin m) (hu : Known (recAt t e v) u) :
    Known (recAt t e v) (shift v i u t e) := by
  intro x g hg
  unfold shift
  rw [S.img_known i _ _ hg,extra_known t e i _ _ hg,hu _ _ hg]
end Saddle.Hard.Rotation
