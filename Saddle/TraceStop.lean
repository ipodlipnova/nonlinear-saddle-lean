import Saddle.TraceSchedule
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Saddle.Hard.Axis Saddle.Resisting Saddle.Oracle Saddle.Simulation
open Saddle.Oracle.Trace
open scoped ENNReal
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {A : Params}
local instance StopMs (n : ℕ) : MeasurableSpace (Pt n) := borel (Pt n)
local instance StopBs (n : ℕ) : BorelSpace (Pt n) := ⟨rfl⟩

namespace Multi
variable (P : Method Ω d) (o : Feed d)

def stopsAt (x : Memory Ω d) (n : ℕ) :=
  halt P ((next P o)^[n] x) = true

theorem hasTime (x : Memory Ω d) : ∃ n, stopsAt P o x n ∨ ¬∃ k, stopsAt P o x k := by
  by_cases he : ∃ k, stopsAt P o x k
  · obtain ⟨k,hk⟩ := he; exact ⟨k,.inl hk⟩
  · exact ⟨0,.inr he⟩

/-- Set to zero when the run never stops. Such seeds have zero probability under
the accuracy requirement on each individual instance. -/
def time (x : Memory Ω d) : ℕ := by
  classical
  exact Nat.find (hasTime P o x)

def charge (j : Oracle.Id) : ℕ → Memory Ω d → ℕ
  | 0, _ => 0
  | n+1, x => (if label P x = j then 1 else 0) + charge j n (next P o x)

def callsAt (j : Oracle.Id) (ω : Ω) :=
  charge P o j (time P o (start ω)) (start ω)

def answerAt (ω : Ω) :=
  out P ((next P o)^[time P o (start ω)] (start ω))

theorem time_meas (ho : ∀ i, Measurable (o i)) : Measurable (time P o) := by
  classical
  have hm (n : ℕ) : MeasurableSet {x | stopsAt P o x n} :=
    measurableSet_eq_fun ((dec_meas P).fst.comp ((next_meas P o ho).iterate n)) measurable_const
  have he : MeasurableSet {x | ∃ k, stopsAt P o x k} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion hm
  exact measurable_find (hasTime P o) (fun n ↦ (hm n).union he.compl)

theorem charge_meas (ho : ∀ i, Measurable (o i)) (j : Oracle.Id) (n : ℕ) :
    Measurable (charge P o j n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (Measurable.ite (measurableSet_eq_fun (dec_meas P).snd.fst measurable_const)
      measurable_const measurable_const).add (ih.comp (next_meas P o ho))

theorem observable (ho : ∀ i, Measurable (o i)) (j : Oracle.Id) :
    Measurable (callsAt P o j) ∧ Measurable (answerAt P o) := by
  have hm : Measurable (start (Ω := Ω) (d := d)) := measurable_id.prodMk measurable_const
  have h := hm.prodMk ((time_meas P o ho).comp hm)
  have hc : Measurable (fun z : Memory Ω d × ℕ ↦ charge P o j z.2 z.1) :=
    measurable_from_prod_countable_left (charge_meas P o ho j)
  have he : Measurable (fun z : Memory Ω d × ℕ ↦ (next P o)^[z.2] z.1) :=
    measurable_from_prod_countable_left fun n ↦ (next_meas P o ho).iterate n
  exact ⟨hc.comp h,(dec_meas P).snd.snd.snd.comp (he.comp h)⟩

theorem at_first (j : Oracle.Id) (n : ℕ) (x : Memory Ω d) (h : stopsAt P o x n)
    (hmin : ∀ k < n, ¬stopsAt P o x k) :
    Finishes P j o x (charge P o j n x) (out P ((next P o)^[n] x)) := by
  induction n generalizing x with
  | zero => exact .stop h
  | succ n ih =>
    have hn : halt P x = false := Bool.eq_false_iff.mpr (hmin 0 (Nat.succ_pos _))
    rw [charge,Function.iterate_succ_apply]
    apply Finishes.ask hn
    · apply ih
      · exact h
      · intro k hk; exact hmin (k+1) (Nat.succ_lt_succ hk)

theorem actual (j : Oracle.Id) (ω : Ω) (h : ∃ k, stopsAt P o (start ω) k) :
    Finishes P j o (start ω) (callsAt P o j ω) (answerAt P o ω) := by
  classical
  apply at_first
  · exact (Nat.find_spec (hasTime P o (start ω))).resolve_right (not_not.mpr h)
  · intro k hk he
    exact Nat.find_min (hasTime P o (start ω)) hk (.inl he)

end Multi
end Saddle.Hard.Sample
