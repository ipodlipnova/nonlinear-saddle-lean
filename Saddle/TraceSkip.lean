import Saddle.TracePaper
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Saddle.Hard.Axis Saddle.Resisting Saddle.Oracle Saddle.Simulation
open Saddle.Oracle.Trace
open scoped ENNReal
variable {d : ℕ} {S T Ω : Type} [TopologicalSpace S] [TopologicalSpace T] [MeasurableSpace Ω]
variable {A : Params} {B : Shape} {σ : Measure Ω} [IsProbabilityMeasure σ]
local instance SkipMs (n : ℕ) : MeasurableSpace (Pt n) := borel (Pt n)
local instance SkipBs (n : ℕ) : BorelSpace (Pt n) := ⟨rfl⟩

namespace Multi
abbrev Letter (d : ℕ) := Oracle.Id × Entry d
abbrev Memory (Ω : Type) (d : ℕ) := Ω × ℕ × (ℕ → Letter d)
abbrev Decision (d : ℕ) := Bool × Oracle.Id × Pt d × Pt d
abbrev Feed (d : ℕ) := Oracle.Id → Access d

/-- Arbitrary measurable decisions on labelled finite transcripts (oldest first).
The last two components are query and output. -/
structure Method (Ω : Type) [MeasurableSpace Ω] (d : ℕ) where
  act : ∀ t : ℕ, Ω × (Fin t → Letter d) → Decision d
  meas : ∀ t, Measurable (act t)

def start (ω : Ω) : Memory Ω d := (ω,0,fun _ ↦ (0,0,0,0))

variable (P : Method Ω d) (j : Oracle.Id) (aux : Feed d)
def dec (x : Memory Ω d) := P.act x.2.1 (x.1,fun i ↦ x.2.2 i.val)
def query (x : Memory Ω d) := (dec P x).2.2.1
def label (x : Memory Ω d) := (dec P x).2.1
def halt (x : Memory Ω d) := (dec P x).1
def out (x : Memory Ω d) := (dec P x).2.2.2

def push (x : Memory Ω d) (a : ℝ × Pt d) : Memory Ω d :=
  (x.1,x.2.1+1,fun i ↦ if i = x.2.1 then (label P x,query P x,a) else x.2.2 i)

def next (x : Memory Ω d) := push P x (aux (label P x) (query P x))

def ready (x : Memory Ω d) := halt P x = true ∨ label P x = j

theorem dec_meas : Measurable (dec P) := by
  let f := fun y : Memory Ω d × ℕ ↦ P.act y.2 (y.1.1,fun i ↦ y.1.2.2 i.val)
  have h : Measurable f := by
    apply measurable_from_prod_countable_left
    intro n
    exact (P.meas n).comp (measurable_fst.prodMk (measurable_pi_lambda _
      (fun i ↦ (measurable_pi_apply i.val).comp measurable_snd.snd)))
  exact h.comp (measurable_id.prodMk measurable_snd.fst)

theorem push_meas {Y : Type} [MeasurableSpace Y]
    {x : Y → Memory Ω d} {a : Y → ℝ × Pt d} (hx : Measurable x) (ha : Measurable a) :
    Measurable (fun y ↦ push P (x y) (a y)) := by
  have hd := (dec_meas P).comp hx
  refine hx.fst.prodMk ((hx.snd.fst.add measurable_const).prodMk ?_)
  apply measurable_pi_lambda
  intro i
  exact Measurable.ite (measurableSet_eq_fun measurable_const hx.snd.fst)
    (hd.snd.fst.prodMk (hd.snd.snd.fst.prodMk ha)) ((measurable_pi_apply i).comp hx.snd.snd)

theorem next_meas (ha : ∀ i, Measurable (aux i)) : Measurable (next P aux) := by
  have hh : Measurable (fun z : Oracle.Id × Pt d ↦ aux z.1 z.2) :=
    measurable_from_prod_countable_right ha
  exact push_meas P measurable_id
    (hh.comp ((dec_meas P).snd.fst.prodMk (dec_meas P).snd.snd.fst))

theorem ready_meas : MeasurableSet {x | ready P j x} :=
  (measurableSet_eq_fun (dec_meas P).fst measurable_const).union
    (measurableSet_eq_fun (dec_meas P).snd.fst measurable_const)

/-- Search to the first stop or paid request. If an impossible transcript
causes an infinite sequence of free requests, use the initial state there. -/
def reach (x : Memory Ω d) (t : ℕ) := ready P j ((next P aux)^[t] x)

theorem found (x : Memory Ω d) : ∃ t, reach P j aux x t ∨ ¬∃ i, reach P j aux x i := by
  by_cases h : ∃ i, reach P j aux x i
  · obtain ⟨i,hi⟩ := h;exact ⟨i,Or.inl hi⟩
  · exact ⟨0,Or.inr h⟩

def waitFor (x : Memory Ω d) := by
  classical
  exact Nat.find (found P j aux x)

def seek (x : Memory Ω d) := (next P aux)^[waitFor P j aux x] x

theorem seek_meas (ha : ∀ i, Measurable (aux i)) : Measurable (seek P j aux) := by
  classical
  have hm (i : ℕ) : MeasurableSet {x | reach P j aux x i} :=
    ((next_meas P aux ha).iterate i) (ready_meas P j)
  have he : MeasurableSet {x | ∃ i, reach P j aux x i} := by
    rw [Set.ofPred_exists];exact MeasurableSet.iUnion hm
  have h : Measurable (waitFor P j aux) :=
    measurable_find (found P j aux) (fun i ↦ (hm i).union he.compl)
  have h' : Measurable (fun z : Memory Ω d × ℕ ↦ (next P aux)^[z.2] z.1) :=
    measurable_from_prod_countable_left fun i ↦ (next_meas P aux ha).iterate i
  exact h'.comp (measurable_id.prodMk h)

variable {P j aux}
theorem at_ready {x : Memory Ω d} (hr : ready P j x) : seek P j aux x = x := by
  classical
  have h : waitFor P j aux x = 0 :=
    Nat.eq_zero_of_le_zero (Nat.find_min' (found P j aux x) (m := 0) (Or.inl hr))
  rw [seek,h,Function.iterate_zero_apply]

theorem seek_next {x : Memory Ω d} (hr : ¬ready P j x)
    (he : ∃ i, reach P j aux (next P aux x) i) :
    (∃ i, reach P j aux x i) ∧ seek P j aux x = seek P j aux (next P aux x) := by
  classical
  let y := next P aux x
  have hs (i : ℕ) : reach P j aux x (i+1) ↔ reach P j aux y i := by
    simp only [reach,Function.iterate_succ_apply,y]
  have h : ∃ i, reach P j aux x i := by
    obtain ⟨i,hi⟩ := he
    exact ⟨i+1,(hs i).mpr hi⟩
  refine ⟨h,?_⟩
  have hy : reach P j aux y (waitFor P j aux y) :=
    (Nat.find_spec (found P j aux y)).resolve_right (not_not.mpr he)
  have hx : reach P j aux x (waitFor P j aux x) :=
    (Nat.find_spec (found P j aux x)).resolve_right (not_not.mpr h)
  have hl : waitFor P j aux x ≤ waitFor P j aux y + 1 :=
    Nat.find_min' (found P j aux x) (Or.inl ((hs _).mpr hy))
  have heq : waitFor P j aux x = waitFor P j aux y + 1 := by
    cases e : waitFor P j aux x with
    | zero => rw [e] at hx; exact (hr hx).elim
    | succ i =>
      rw [e] at hx
      have hu : waitFor P j aux y ≤ i := Nat.find_min' (found P j aux y) (Or.inl ((hs i).mp hx))
      omega
  rw [seek,heq,Function.iterate_succ_apply]
  rfl

end Multi

end Saddle.Hard.Sample

