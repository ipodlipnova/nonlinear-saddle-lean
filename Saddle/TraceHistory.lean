import Saddle.TraceUpper
import Saddle.CappedTree
import Saddle.Sharp
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Saddle.Hard.Axis Saddle.Resisting Saddle.Oracle Saddle.Simulation
open Saddle.Oracle.Trace
open scoped ENNReal
variable {d : ℕ} {S T Ω : Type} [TopologicalSpace S] [TopologicalSpace T] [MeasurableSpace Ω]
variable {A : Params} {B : Shape} {σ : Measure Ω} [IsProbabilityMeasure σ]
local instance TraceHistoryMs (n : ℕ) : MeasurableSpace (Pt n) := borel (Pt n)
local instance TraceHistoryBs (n : ℕ) : BorelSpace (Pt n) := ⟨rfl⟩

def which : Tree (V d) → Oracle.Id
  | .done _ => 0
  | .ask i _ _ => i

namespace Tape
variable {p : S → Tree (V d)}

theorem move (hp : Regular p) {v : S → Pt d} (hv : Continuous v) :
    Regular (fun a ↦ step (v a) (p a)) := by
  cases hp with
  | done f hf => exact .done _ hf
  | ask i x k hx hk => exact hk.pre (continuous_id.prodMk hv)

theorem tape (hp : Regular p) (t : ℕ) {v : S → ℕ → Pt d} (hv : Continuous v) :
    Regular (fun a ↦ after (p a) t (v a)) := by
  induction t with
  | zero => exact hp
  | succ t ih => exact move ih ((continuous_apply t).comp hv)

theorem decisions (hp : Regular p) :
    Continuous (fun a ↦ nextQuery (p a)) ∧ Continuous (fun a ↦ result (p a)) ∧
    ∃ (i : Oracle.Id) (b : Bool), ∀ a, which (p a) = i ∧ halted (p a) = b := by
  cases hp with
  | done f hf => exact ⟨continuous_const,hf,0,true,fun _ ↦ ⟨rfl,rfl⟩⟩
  | ask i x k hx hk => exact ⟨hx,continuous_const,i,false,fun _ ↦ ⟨rfl,rfl⟩⟩

/-- On each history length the next label and the stop bit are fixed.
The query and the output are continuous on the whole tape space. -/
theorem whole {q : Tree (V d)} (h : Regular (fun _ : Unit ↦ q)) (t : ℕ) :
    Continuous (fun v ↦ nextQuery (after q t v)) ∧ Continuous (fun v ↦ result (after q t v)) ∧
    ∃ (i : Oracle.Id) (b : Bool), ∀ v, which (after q t v) = i ∧ halted (after q t v) = b :=
  decisions (tape (h.pre (f := fun _ : ℕ → Pt d ↦ ()) continuous_const) t continuous_id)

theorem borelRules {q : Tree (V d)} (h : Regular (fun _ : Unit ↦ q)) :
    BorelRules (fun _ : Ω ↦ q) := by
  intro t
  obtain ⟨hq,hr,_,b,hb⟩ := whole h t
  refine ⟨hq.measurable.comp measurable_snd,hr.measurable.comp measurable_snd,?_⟩
  simp only [fun v ↦ (hb v).2]
  exact measurable_const

/-- The order of the three calls is part of the decision on a transcript. -/
def labelled (P : Ω → Tree (V d)) :=
  ∀ (Y : Type) [MeasurableSpace Y] (s : Y → Ω) (l : Y → History (V d)),
    Measurable s → Records l →
    Measurable (fun y ↦ which (resume (P (s y)) (l y))) ∧
    Measurable (fun y ↦ nextQuery (resume (P (s y)) (l y))) ∧
    Measurable (fun y ↦ halted (resume (P (s y)) (l y))) ∧
    Measurable (fun y ↦ result (resume (P (s y)) (l y)))

theorem allRules {q : Tree (V d)} (h : Regular (fun _ : Unit ↦ q)) :
    labelled (fun _ : Ω ↦ q) := by
  intro Y _ s l _ hl
  obtain ⟨t,ht,hm⟩ := hl.replies
  have hr (y : Y) : resume q (l y) = after q t (pastReplies (l y)) := by
    rw [← ht y,on_replies]
  obtain ⟨hq,ho,i,b,hb⟩ := whole h t
  simp only [hr, fun v ↦ (hb v).1,fun v ↦ (hb v).2]
  exact ⟨measurable_const,hq.measurable.comp hm,measurable_const,ho.measurable.comp hm⟩

def policy (q : Tree (V d)) : Rules d where
  ask := nextQuery ∘ resume q
  halt := halted ∘ resume q
  out := result ∘ resume q

theorem joint {q : Tree (V d)} (h : Regular (fun _ : Unit ↦ q)) :
    JointRules (fun _ : Ω ↦ policy q) :=
  fun Y _ s l hs hl ↦ (allRules h Y s l hs hl).2
end Tape

end Saddle.Hard.Sample

