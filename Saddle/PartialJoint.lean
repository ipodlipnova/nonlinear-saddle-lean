import Saddle.TraceActual
import Saddle.TracePartial
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Saddle.Hard.Axis Saddle.Resisting Saddle.Oracle Saddle.Simulation
open Saddle.Oracle.Trace
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
local instance (n : ℕ) : MeasurableSpace (Pt n) := borel (Pt n)
local instance (n : ℕ) : BorelSpace (Pt n) := ⟨rfl⟩

namespace Multi.Partial

/-- Each request selects just one of the two vector components.
The scalar, if available, is unchanged. For gradient-only access it may be set to zero. -/
def project (i : Oracle.Id) (a : ℝ × Pt d) : ℝ × Pt d :=
  (a.1,Finite.part i a.2)

def channel (O : Access d) : Feed d := fun i z ↦ project i (O z)

theorem project_meas : Measurable (fun z : Oracle.Id × ℝ × Pt d ↦ project z.1 z.2) := by
  apply measurable_from_prod_countable_right
  intro i
  have hc : Continuous (project (d := d) i) := by
    unfold project Finite.part pair
    by_cases h : i = 0 <;> simp only [h,if_true,if_false] <;> fun_prop
  exact hc.measurable

variable (P : Method Ω d)

/-- Reconstruct all labels and partial replies from full replies, including on
inconsistent transcripts. Queries need only be read from the old policy. -/
def record (u : Ω) : History (V d) → Memory Ω d
  | [] => start u
  | a :: l =>
    let x := record u l
    push P x (project (label P x) a.2)

def joint (u : Ω) : Rules d where
  ask := query P ∘ record P u
  halt := halt P ∘ record P u
  out := out P ∘ record P u

theorem joint_finite : FiniteHistory (joint P) := by
  apply (joint_iff_finite _).mp
  intro Y _ s l hs hl
  have hm : Measurable (fun y ↦ record P (s y) (l y)) := by
    induction hl with
    | empty => exact hs.prodMk measurable_const
    | cons h _ ih =>
      exact push_meas P ih (project_meas.comp (((dec_meas P).comp ih).snd.fst.prodMk h.snd))
  have he := (dec_meas P).comp hm
  exact ⟨he.snd.snd.fst,he.fst,he.snd.snd.snd⟩

theorem on_book (u : Ω) (O : Access d) (t : ℕ) :
    record P u ((joint P u).logbook O t) = (next P (channel O))^[t] (start u) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Rules.logbook,record,Function.iterate_succ_apply',← ih]
    rfl

theorem stop_joint (u : Ω) (O : Access d) (t : ℕ) :
    (joint P u).stops O t ↔ stopsAt P (channel O) (start u) t := by
  unfold Rules.stops stopsAt
  change halt P (record P u ((joint P u).logbook O t)) = true ↔ _
  rw [on_book]

/-- Every measurable partial policy can be run with one full call per partial call,
with the same first stopping time and output, for every seed and oracle. -/
theorem one_for_one (u : Ω) (O : Access d) :
    (joint P u).index O = time P (channel O) (start u) ∧
    (joint P u).out ((joint P u).logbook O ((joint P u).index O)) =
      answerAt P (channel O) u := by
  classical
  have he : (joint P u).index O = time P (channel O) (start u) := by
    unfold Rules.index time
    apply Nat.find_congr'
    intro n
    simp only [stop_joint]
  refine ⟨he,?_⟩
  change out P (record P u ((joint P u).logbook O ((joint P u).index O))) = _
  rw [on_book,he]; rfl

end Multi.Partial
end Saddle.Hard.Sample
