import Saddle.ConcreteFrames
import Saddle.Cap

noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Topology Filter
open scoped ENNReal RealInnerProductSpace
variable {n m k d : ℕ} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
open Saddle.Hard.Axis Saddle.Resisting Saddle.Oracle Saddle.Simulation
local instance (j : ℕ) : MeasurableSpace (Pt j) := borel (Pt j)
local instance (j : ℕ) : BorelSpace (Pt j) := ⟨rfl⟩
variable {D T : ℕ} {p : Rules D}

variable {B : Shape} {ε : ℝ} {μ : Measure X}

def pastReplies : History (V d) → ℕ → Pt d
  | [] => fun _ ↦ 0
  | a :: l => fun i ↦ if i = l.length then a.2.2 else pastReplies l i

theorem on_replies (p : Tree (V d)) (l : History (V d)) :
    after p l.length (pastReplies l) = resume p l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h : after p l.length (pastReplies (a::l)) = after p l.length (pastReplies l) :=
      after_congr p l.length fun i hi ↦ by simp only [pastReplies,if_neg hi.ne]
    change step (pastReplies (a::l) l.length) (after p l.length (pastReplies (a::l))) = _
    rw [h,ih]
    simp only [pastReplies,if_true,resume]

theorem Records.replies {l : Y → History (V d)} (h : Records l) :
    ∃ t : ℕ, (∀ y, (l y).length = t) ∧ Measurable (fun y ↦ pastReplies (l y)) := by
  induction h with
  | empty => exact ⟨0,fun _ ↦ rfl,measurable_const⟩
  | cons ha _ ih =>
    obtain ⟨t,ht,hm⟩ := ih
    refine ⟨t+1,fun y ↦ by simp only [List.length_cons,ht],?_⟩
    apply measurable_pi_lambda
    intro i
    by_cases hh : i = t
    · simp only [pastReplies,ht,if_pos hh];exact ha.snd.snd
    · simp only [pastReplies,ht,if_neg hh];exact (measurable_pi_apply i).comp hm

def capped (p : Tree (V d)) (T : ℕ) : Rules d where
  ask := nextQuery ∘ resume p
  out := result ∘ resume p
  halt := fun l ↦ decide (l.length = T)

theorem capped_joint {p : Tree (V d)} (T : ℕ) (hp : BorelRules (fun _ : Unit ↦ p)) :
    JointRules (fun _ : Unit ↦ capped p T) := by
  intro Y _ s l hs hl
  obtain ⟨t,ht,hm⟩ := hl.replies
  have hr (y : Y) : resume p (l y) = after p t (pastReplies (l y)) := by
    rw [← ht y,on_replies]
  simp only [capped,Function.comp_apply,hr,ht]
  exact ⟨(hp t).1.comp (hs.prodMk hm),measurable_const,(hp t).2.1.comp (hs.prodMk hm)⟩

theorem capped_output (p : Tree (V d)) (T : ℕ) (w : Full (V d) (V d) B) :
    (capped p T).predict T ((capped p T).logbook (fullInfo w) T) = result (remaining p w T) := by
  have h (t : ℕ) : ((capped p T).logbook (fullInfo w) t).length = t := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Rules.logbook,List.length_cons,ih]
  have hf : (capped p T).first (fullInfo w) T := by
    constructor
    · change decide (((capped p T).logbook (fullInfo w) T).length = T) = true
      exact decide_eq_true (h T)
    · intro j hj
      change decide (((capped p T).logbook (fullInfo w) j).length = T) = false
      rw [h j];exact decide_eq_false hj.ne
  rw [Rules.predict_eq _ _ hf le_rfl,Rules.actual]
  rfl

def HistoryLaw.gradient (D : HistoryLaw d T B ε μ) : HardLaw d T B ε μ where
  task := D.task
  center := D.center
  saddle := D.saddle
  positive := D.positive
  obs := D.obs.snd
  point := D.point
  fail := by
    intro p hp
    have h := D.bad _ (capped_joint T hp)
    simp only [capped_output] at h
    exact h

theorem fixed_bilinear : FixedBilinear := by
  intro B hz ε he hh
  obtain ⟨d,X,m,μ,hμ,⟨D⟩⟩ := Rotation.fixed_info B hz ε he hh
  exact ⟨d,X,m,μ,hμ,⟨D.gradient⟩⟩

theorem tight_case : TightCase := tight_of_fixed fixed_bilinear
end Saddle.Hard.Sample

