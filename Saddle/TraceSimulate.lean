import Saddle.TraceSkip
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Saddle.Hard.Axis Saddle.Resisting Saddle.Oracle Saddle.Simulation
open Saddle.Oracle.Trace
open scoped ENNReal
variable {d : ℕ} {S T Ω : Type} [TopologicalSpace S] [TopologicalSpace T] [MeasurableSpace Ω]
variable {A : Params} {B : Shape} {σ : Measure Ω} [IsProbabilityMeasure σ]
local instance SimMultiMs (n : ℕ) : MeasurableSpace (Pt n) := borel (Pt n)
local instance SimMultiBs (n : ℕ) : BorelSpace (Pt n) := ⟨rfl⟩

namespace Multi
variable (P : Method Ω d) (j : Oracle.Id) (aux : Feed d)

def replayPaid (ω : Ω) : History (V d) → Memory Ω d
  | [] => seek P j aux (start ω)
  | r :: l => seek P j aux (push P (replayPaid ω l) r.2)

def single (ω : Ω) : Rules d where
  ask := query P ∘ replayPaid P j aux ω
  halt := halt P ∘ replayPaid P j aux ω
  out := out P ∘ replayPaid P j aux ω

theorem single_joint (ha : ∀ i, Measurable (aux i)) : JointRules (single P j aux) := by
  intro Y _ s l hs hl
  have hm : Measurable (fun y ↦ replayPaid P j aux (s y) (l y)) := by
    induction hl with
    | empty => exact (seek_meas P j aux ha).comp (hs.prodMk measurable_const)
    | cons h _ ih => exact (seek_meas P j aux ha).comp (push_meas P ih h.snd)
  have he := (dec_meas P).comp hm
  exact ⟨he.snd.snd.fst,he.fst,he.snd.snd.snd⟩

/-- Finite actual executions. No limit at all on intervening free calls. -/
inductive Finishes (o : Feed d) : Memory Ω d → ℕ → Pt d → Prop
  | stop {x} (h : halt P x = true) : Finishes o x 0 (out P x)
  | ask {x n z} (h : halt P x = false) (rest : Finishes o (next P o x) n z) :
      Finishes o x ((if label P x = j then 1 else 0)+n) z

variable {P j aux}
theorem finishes_seek {o : Feed d} (he : ∀ i, i ≠ j → o i = aux i)
    {x : Memory Ω d} {n : ℕ} {z : Pt d} (h : Finishes P j o x n z) :
    ∃ i, reach P j aux x i := by
  induction h with
  | stop hs => exact ⟨0,Or.inl hs⟩
  | @ask x n z hs _ ih =>
    by_cases hj : label P x = j
    · exact ⟨0,Or.inr hj⟩
    · have hq : next P o x = next P aux x := by unfold next;rw [he _ hj]
      rw [hq] at ih
      exact (seek_next (x := x) (by simp [ready,hs,hj]) ih).1

def From (q : Rules d) (O : Access d) (k n : ℕ) (z : Pt d) :=
  q.halt (q.logbook O (k+n)) = true ∧ q.out (q.logbook O (k+n)) = z ∧
  ∀ i, k ≤ i → i < k+n → q.halt (q.logbook O i) = false

theorem follows {o : Feed d} (he : ∀ i, i ≠ j → o i = aux i)
    {x : Memory Ω d} {n : ℕ} {z : Pt d} (h : Finishes P j o x n z)
    (ω : Ω) (k : ℕ) (hk : replayPaid P j aux ω
      ((single P j aux ω).logbook (o j) k) = seek P j aux x) :
    From (single P j aux ω) (o j) k n z := by
  induction h generalizing k with
  | @stop x hs =>
    rw [at_ready (Or.inl hs : ready P j x)] at hk
    refine ⟨?_,?_,by intros;omega⟩ <;> simp only [Nat.add_zero,single,Function.comp_apply] at hk ⊢
    · rw [hk];exact hs
    · rw [hk]
  | @ask x n z hs rest ih =>
    by_cases hj : label P x = j
    · rw [at_ready (Or.inr hj : ready P j x)] at hk
      have hh : (single P j aux ω).halt ((single P j aux ω).logbook (o j) k) = false :=
        (congrArg (halt P) hk).trans hs
      have hk' : replayPaid P j aux ω ((single P j aux ω).logbook (o j) (k+1)) =
          seek P j aux (next P o x) := by
        rw [Rules.logbook]
        dsimp only [single,Function.comp_apply,replayPaid] at hk ⊢
        rw [hk,next,hj]
      obtain ⟨h₁,h₂,h₃⟩ := ih (k+1) hk'
      rw [if_pos hj]
      unfold From
      rw [← add_assoc]
      refine ⟨h₁,h₂,?_⟩
      intro i hi hu
      rcases hi.eq_or_lt with rfl|hlt
      · exact hh
      · exact h₃ i hlt hu
    · have hq : next P o x = next P aux x := by unfold next;rw [he _ hj]
      have hnext := finishes_seek he rest
      rw [hq] at hnext
      rw [(seek_next (x := x) (by simp [ready,hs,hj]) hnext).2,← hq] at hk
      rw [if_neg hj,zero_add]
      exact ih k hk

theorem simulation {o : Feed d} (he : ∀ i, i ≠ j → o i = aux i)
    {ω : Ω} {n : ℕ} {z : Pt d} (h : Finishes P j o (start ω) n z) :
    let q := single P j aux ω
    q.first (o j) n ∧ q.out (q.logbook (o j) n) = z := by
  obtain ⟨h₁,h₂,h₃⟩ := follows he h ω 0 rfl
  rw [zero_add] at h₁ h₂ h₃
  exact ⟨⟨h₁,fun i hi ↦ h₃ i (Nat.zero_le _) hi⟩,h₂⟩

end Multi

end Saddle.Hard.Sample

