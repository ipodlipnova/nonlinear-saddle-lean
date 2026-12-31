import Saddle.OriginalRandom

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}


open scoped ENNReal
local instance (n : ℕ) : MeasurableSpace (Pt n) := borel (Pt n)
local instance (n : ℕ) : BorelSpace (Pt n) := ⟨rfl⟩
variable {B : Shape} {X Ω : Type} [MeasurableSpace Ω] [MeasurableSpace X]
variable {P : Ω → Tree (V d)} {w : X → Full (V d) (V d) B}

theorem after_congr (p : Tree (V d)) (t : ℕ) {u v : ℕ → Pt d}
    (h : ∀ i < t, u i = v i) : after p t u = after p t v := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change step (u t) (after p t u) = step (v t) (after p t v)
    rw [h t (by omega), ih (fun i hi ↦ h i (by omega))]

def tape (p : Tree (V d)) (u : Full (V d) (V d) B) : ℕ → ℕ → Pt d
  | 0 => fun _ ↦ 0
  | t+1 => fun i ↦ if i = t then u.reply (nextQuery (remaining p u t)) else tape p u t i

theorem read_tape (p : Tree (V d)) (u : Full (V d) (V d) B) (t : ℕ) :
    after p t (tape p u t) = remaining p u t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : after p t (tape p u (t+1)) = after p t (tape p u t) :=
      after_congr p t fun i hi ↦ by simp only [tape, if_neg hi.ne]
    change step (tape p u (t+1) t) (after p t (tape p u (t+1))) = _
    rw [h,ih]
    simp only [tape,if_true]
    rfl

theorem BorelRules.fixSeed (hp : BorelRules P) (ω : Ω) :
    BorelRules (fun _ : Unit ↦ P ω) := by
  intro t
  have hm : Measurable (fun z : Unit × (ℕ → Pt d) ↦ (ω,z.2)) :=
    measurable_const.prodMk measurable_snd
  exact ⟨(hp t).1.comp hm, (hp t).2.1.comp hm, (hp t).2.2.comp hm⟩

theorem seen (hp : BorelRules P)
    (hw : Measurable (fun z : X × Pt d ↦ (w z.1).reply z.2)) (t : ℕ) :
    Measurable (fun z : X × Ω ↦ tape (P z.2) (w z.1) t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hq : Measurable (fun z : X × Ω ↦ nextQuery (remaining (P z.2) (w z.1) t)) := by
      simp only [← read_tape]
      exact (hp t).1.comp (measurable_snd.prodMk ih)
    apply measurable_pi_lambda
    intro i
    by_cases h : i = t
    · simp only [tape,h,if_true]
      exact hw.comp (measurable_fst.prodMk hq)
    · simp only [tape,h,if_false]
      exact (measurable_pi_apply i).comp ih

theorem distance_cont (A : Params) : Continuous (fun z : Pt d × Pt d ↦ distance A z.1 z.2) := by
  unfold distance
  fun_prop

end Sample
end Saddle.Hard
