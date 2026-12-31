import Saddle.Acquire

noncomputable section
namespace Saddle.Hard.Rotation
open Real MeasureTheory Topology Filter
open scoped ENNReal RealInnerProductSpace
variable {n m k d : ℕ} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
open Saddle.Hard.Sample.Frame
variable {e : V n} {t : ℕ} {v : GroupR m n → Fin d → V n}
variable {i : Fin m} {u : GroupR m n → V n}

variable {a b : GroupR m n → V n}
def swapAt (i : Fin m) (a b : GroupR m n → V n) (x : GroupR m n) : GroupR m n :=
  fun j ↦ if j = i then mirror (b x-a x) else 1

def orthFree (t : ℕ) (e : V n) (v : GroupR m n → Fin d → V n) (i : Fin m)
    (a : GroupR m n → V n) :=
  ∀ x, ‖a x‖ = 1 ∧ (∀ j, ⟪images v i x j,a x⟫ = 0) ∧ ⟪extra t e i x,a x⟫ = 0

theorem swap_fixes (ha : orthFree t e v i a) (hb : orthFree t e v i b)
    (x : GroupR m n) : recAt t e v x (swapAt i a b x) := by
  intro j
  by_cases hj : j = i
  · subst j
    simp only [swapAt,if_true]
    constructor
    · intro l;apply mirror_mem
      rw [real_inner_comm,inner_sub_right,(ha x).2.1,(hb x).2.1,sub_zero]
    · apply mirror_mem;rw [real_inner_comm,inner_sub_right,(ha x).2.2,(hb x).2.2,sub_zero]
  · simp [swapAt,hj,app_one]

theorem exchange (ha : orthFree t e v i a) (hb : orthFree t e v i b)
    (hk : Known (recAt t e v) a) (x : GroupR m n) :
    pull i a (swapAt i a b x*x) = pull i b x := by
  let g := swapAt i a b x
  apply ((g*x) i).injective
  change (g i*x i) ((g i*x i)⁻¹ (a (g*x))) = (g i*x i) ((x i)⁻¹ (b x))
  rw [appinv,app_mul,appinv,hk x g (swap_fixes ha hb x)]
  unfold g swapAt
  rw [if_pos rfl,mirror_send ((hb x).1.trans (ha x).1.symm)]

theorem swap_invariant (S : Ready (recAt t e v))
    (ha : orthFree t e v i a) (hb : orthFree t e v i b)
    (hma : Measurable a) (hmb : Measurable b)
    (hka : Known (recAt t e v) a) (hkb : Known (recAt t e v) b) :
    MeasurePreserving (fun x ↦ swapAt i a b x*x) (haar (GroupR m n)) (haar (GroupR m n)) := by
  refine S.inv _ ?_ ?_ (swap_fixes ha hb)
  · apply measurable_pi_lambda;intro j
    by_cases hj : j = i
    · simp only [swapAt,if_pos hj];exact mirror_meas.comp (hmb.sub hma)
    · simp only [swapAt,if_neg hj];exact measurable_const
  · intro x g h;unfold swapAt;rw [hka _ _ h,hkb _ _ h]

theorem pull_orth (h : orthFree t e v i a) (x : GroupR m n) :
    ‖pull i a x‖ = 1 ∧ ∀ j, ⟪v x j,pull i a x⟫ = 0 := by
  constructor
  · exact (((x i)⁻¹).norm_map _).trans (h x).1
  intro j
  rw [← (x i).inner_map_map, pull,appinv]; exact (h x).2.1 j
end Saddle.Hard.Rotation
