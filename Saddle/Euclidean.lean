import Saddle.Overlap

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Design
variable (D : Design)

abbrev Vec := EuclideanSpace ℝ (Fin (D.size+1))
def pad (x : D.Vec) (i : ℕ) := if hi : i < D.size+1 then x ⟨i,hi⟩ else 0
def target : D.Vec := WithLp.toLp 2 fun i ↦ D.profile i.val
def F (u v : ℝ) (x y : D.Vec) := D.obj u v (D.pad x) (D.pad y)
def grad (u v : ℝ) (x y : D.Vec) := gradient (fun a ↦ D.F u v a y) x

theorem pad_mass (x : D.Vec) : mass D.size (D.pad x) = ‖x‖^2 := by
  rw [mass,← Fin.sum_univ_eq_sum_range,EuclideanSpace.norm_sq_eq]
  exact sum_congr rfl fun i _ ↦ by simp only [pad, dif_pos i.isLt,Real.norm_eq_abs,sq_abs]

theorem pad_sub (x y : D.Vec) : D.pad x - D.pad y = D.pad (x-y) := by
  ext i; simp only [pad,Pi.sub_apply]; split <;> simp

theorem pad_line (x z : D.Vec) (t : ℝ) : D.pad (x+t • z) = line (D.pad x) (D.pad z) t := by
  ext i; simp only [pad,line]; split <;> simp

section Smooth
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : ℕ}
def Sm (n : ℕ) (x : Z → Seq) := ∀ i, ContDiff ℝ n fun z ↦ x z i

theorem sm_pad {x : Z → D.Vec} (hx : ContDiff ℝ n x) : Sm n (fun z ↦ D.pad (x z)) := by
  intro i
  by_cases hi : i < D.size+1
  · simp only [pad,dif_pos hi]
    exact (EuclideanSpace.proj (𝕜 := ℝ) ⟨i,hi⟩).contDiff.comp hx
  · simp only [pad,dif_neg hi]; exact contDiff_const

variable {x y : Z → Seq}
theorem sm_E (j : ℕ) (hx : Sm n x) : Sm n (fun z ↦ D.E j (x z)) := by
  intro i
  simp only [E,extract]
  split
  · exact (hx _).div_const _
  · exact hx _

theorem sm_S (u : ℝ) (j : ℕ) (hx : Sm n x) : Sm n (fun z ↦ D.S u j (x z)) := by
  intro i
  exact contDiff_const.mul (D.sm_E j hx i)

theorem sm_energy (r : ℕ) (hx : Sm n x) : ContDiff ℝ n fun z ↦ diffEnergy r (x z) := by
  have hh (i : ℕ) : ContDiff ℝ n fun z ↦ scaled r (x z) i := by
    unfold scaled; split
    · exact hx _
    · exact contDiff_const.mul (hx _)
  exact ContDiff.sum (f := fun i z ↦ diff r (x z) i ^ 2)
    fun i _ ↦ (contDiff_const.mul ((hh i).sub (hh (i+1)))).pow _

theorem sm_U (r : ℕ) (hx : Sm n x) : ContDiff ℝ n fun z ↦ U r (x z) := by
  have he := sm_energy r hx
  have hd : ContDiff ℝ n fun z ↦ radius r (x z) := by
    apply ((contDiff_const.add ((hx 0).pow 2)).add he).sqrt
    intro z; linarith [sq_nonneg (x z 0),energy_pos r (x z)]
  exact ((((contDiff_const.mul he).add
    (contDiff_const.mul (((hd.sub (hx 0))).pow 2))).add (hx 0)).add
      ((pen_smooth n).comp (hx 0))).add ((pen_smooth n).comp (hx r))

theorem sm_block (M : ℝ) (r : ℕ) (hx : Sm n x) (hy : Sm n y) :
    ContDiff ℝ n fun z ↦ block M r (x z) (y z) :=
  (contDiff_const.mul ((sm_U r hx).sub (sm_U r hy))).add
    ((coupling_smooth n).comp ((hx 0).prodMk ((hy 0).prodMk ((hx r).prodMk (hy r)))))

theorem sm_solo (u v : ℝ) (hx : Sm n x) : ContDiff ℝ n fun z ↦ D.solo u v (x z) := by
  unfold solo nodeTerm
  refine ((contDiff_const.mul (hx 0)).add ?_).add ?_
  · apply ContDiff.sum; intro j _; exact contDiff_const.mul ((hx _).pow 2)
  · apply ContDiff.sum; intro j _; exact contDiff_const.mul (sm_energy _ (D.sm_E j hx))

theorem sm_F (u v : ℝ) {a b : Z → D.Vec} (ha : ContDiff ℝ n a) (hb : ContDiff ℝ n b) :
    ContDiff ℝ n fun z ↦ D.F u v (a z) (b z) := by
  have hx := D.sm_pad ha
  have hy := D.sm_pad hb
  unfold F obj
  refine ((D.sm_solo u v hx).sub (D.sm_solo v u hy)).add ?_
  apply ContDiff.sum
  intro j _
  exact contDiff_const.mul (sm_block _ _ (D.sm_S u j hx) (D.sm_S v j hy))
end Smooth

theorem grad_at (u v : ℝ) (x y : D.Vec) :
    HasGradientAt (fun a ↦ D.F u v a y) (D.grad u v x y) x :=
  ((D.sm_F (n := 1) u v contDiff_id contDiff_const).differentiable (by simp) x).hasGradientAt

theorem representation (u v : ℝ) (x y z : D.Vec) :
    ⟪D.grad u v x y,z⟫ = D.d1 u v (D.pad x) (D.pad y) (D.pad z) := by
  have ht := Saddle.Oracle.line_derivative (D.grad_at u v · y) x z 0
  simp only [zero_smul,add_zero] at ht
  unfold F at ht
  simp only [pad_line] at ht
  exact ht.unique (D.objective_jet _ _ _ _ _).first

end Design
end Saddle.Hard
