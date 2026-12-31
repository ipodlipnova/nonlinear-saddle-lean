import Saddle.Rounds

noncomputable section
namespace Saddle.Hard.Rotation
open Real MeasureTheory Topology Filter
open scoped ENNReal RealInnerProductSpace
variable {n m k d : ℕ} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
open Saddle.Hard.Sample.Frame
variable {e : V n} {t : ℕ} {v : GroupR m n → Fin d → V n}
variable {i : Fin m} {u : GroupR m n → V n}

def canonical (t : ℕ) (e : V n) (w : Fin d → V n) (i : Fin m) (z : V n) :=
  ∀ r : Rot n, (∀ j, r (w j) = w j) → r (part t e i) = part t e i → r z = z

theorem fixedAt.canonical (h : fixedAt (recAt t e v) i u) (x : GroupR m n) :
    canonical t e (v x) i ((x i)⁻¹ (u x)) := by
  intro r hr he
  let g : GroupR m n := fun j ↦ if j = i then x i * r * (x i)⁻¹ else 1
  have hg : recAt t e v x g := by
    intro j
    by_cases hj : j = i
    · subst j
      simp only [g,if_true,images,extra,app_mul,invapp,hr,he,and_self,implies_true]
    · simp [g,hj,app_one]
  have hx := congrArg (fun z ↦ (x i)⁻¹ z) (h x g hg)
  simpa only [g,if_true,app_mul,invapp] using hx

theorem canonical.transfer {x g : GroupR m n} {z : V n} {l : Fin m}
    (h : canonical t e (v x) i z) (hg : recAt (t+1) e v x g)
    (hl : l.val ≤ i.val+1) : g l (x l z) = x l z := by
  let r := (x l)⁻¹ * g l * x l
  have hf (w : V n) (hw : g l (x l w) = x l w) : r w = w := by
    simp only [r,app_mul,hw,invapp]
  have he : r (part t e i) = part t e i := by
    by_cases hi : i.val < t
    · apply hf
      simpa only [extra,part,if_pos hi,if_pos (show l.val < t+1 by omega)] using (hg l).2
    · simp [part,hi]
  have hh := congrArg (fun a ↦ x l a) (h r (fun j ↦ hf _ ((hg l).1 j)) he)
  simpa only [r,app_mul,appinv] using hh

theorem canonical.span {z : V n} {w : Fin d → V n}
    (h : canonical t e w i z) (hi : t ≤ i.val) : ∃ a : Fin d → ℝ, z = ∑ j, a j • w j := by
  let W := Submodule.span ℝ (Set.range w)
  have he := h W.reflection (fun j ↦ (Submodule.reflection_eq_self_iff _).mpr
    (Submodule.subset_span (Set.mem_range_self j))) (by simp [part,not_lt.mpr hi])
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    ((Submodule.reflection_eq_self_iff _).mp he)
  exact ⟨a,ha.symm⟩
end Saddle.Hard.Rotation

