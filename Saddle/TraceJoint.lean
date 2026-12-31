import Saddle.TraceHistory
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Saddle.Hard.Axis Saddle.Resisting Saddle.Oracle Saddle.Simulation
open Saddle.Oracle.Trace
open scoped ENNReal
variable {d : ℕ} {S T Ω : Type} [TopologicalSpace S] [TopologicalSpace T] [MeasurableSpace Ω]
variable {A : Params} {B : Shape} {σ : Measure Ω} [IsProbabilityMeasure σ]
local instance TraceJointMs (n : ℕ) : MeasurableSpace (Pt n) := borel (Pt n)
local instance TraceJointBs (n : ℕ) : BorelSpace (Pt n) := ⟨rfl⟩

abbrev Entry (d : ℕ) := Pt d × ℝ × Pt d
variable {Y : Type} [MeasurableSpace Y]

theorem Records.vector {n : ℕ} {u : Y → Fin n → Entry d} (hu : Measurable u) :
    Records (fun y ↦ List.ofFn (u y)) := by
  induction n with
  | zero => simp only [List.ofFn_zero]; exact .empty
  | succ n ih =>
    simp only [List.ofFn_succ]
    exact .cons ((measurable_pi_apply 0).comp hu) (ih (u := fun y i ↦ u y i.succ)
      (measurable_pi_lambda _ (fun i ↦ (measurable_pi_apply i.succ).comp hu)))

theorem Records.pack {l : Y → History (V d)} (h : Records l) :
    ∃ (n : ℕ) (u : Y → Fin n → Entry d), Measurable u ∧ ∀ y, l y = List.ofFn (u y) := by
  induction h with
  | empty => exact ⟨0,fun _ ↦ Fin.elim0,measurable_const,fun _ ↦ by simp⟩
  | @cons l a ha _ ih =>
    obtain ⟨n,u,hu,he⟩ := ih
    refine ⟨n+1,fun y ↦ Fin.cons (a y) (u y),?_,?_⟩
    · apply measurable_pi_lambda
      intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using ha
      | succ i => simp only [Fin.cons_succ]; exact (measurable_pi_apply i).comp hu
    · intro y
      simp only [he,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]

/-- Ordinary joint measurability for each finite transcript length. -/
def FiniteHistory (P : Ω → Rules d) :=
  ∀ n : ℕ, Measurable (fun z : Ω × (Fin n → Entry d) ↦ (P z.1).ask (List.ofFn z.2)) ∧
    Measurable (fun z : Ω × (Fin n → Entry d) ↦ (P z.1).halt (List.ofFn z.2)) ∧
    Measurable (fun z : Ω × (Fin n → Entry d) ↦ (P z.1).out (List.ofFn z.2))

theorem joint_iff_finite (P : Ω → Rules d) : JointRules P ↔ FiniteHistory P := by
  constructor
  · intro h n
    exact h _ Prod.fst _ measurable_fst (Records.vector
      (u := fun x : Ω × (Fin n → Entry d) ↦ x.2) measurable_snd)
  · intro h Y _ s l hs hl
    obtain ⟨n,u,hu,he⟩ := hl.pack
    simp only [he]
    exact ⟨(h n).1.comp (hs.prodMk hu),(h n).2.1.comp (hs.prodMk hu),
      (h n).2.2.comp (hs.prodMk hu)⟩

/-- Even past labels, values and queries may be included in the transcript.
Only the vector part of each answer is used. -/
def LabelHistory (P : Ω → Tree (V d)) :=
  ∀ n : ℕ, Measurable (fun z : Ω × (Fin n → Oracle.Id × Entry d) ↦
    let r := resume (P z.1) (List.ofFn fun i ↦ (z.2 i).2)
    (which r,nextQuery r,halted r,result r))

theorem Tape.labels {p : Tree (V d)} (h : Regular (fun _ : Unit ↦ p)) :
    LabelHistory (fun _ : Ω ↦ p) := by
  intro n
  let u := fun z : Ω × (Fin n → Oracle.Id × Entry d) ↦ fun i ↦ (z.2 i).2
  have hu : Measurable u := measurable_pi_lambda _ (fun i ↦
    ((measurable_pi_apply i).comp measurable_snd).snd)
  obtain ⟨hi,hq,hb,hr⟩ := allRules h _ Prod.fst _ measurable_fst (Records.vector hu)
  exact hi.prodMk (hq.prodMk (hb.prodMk hr))

end Saddle.Hard.Sample

