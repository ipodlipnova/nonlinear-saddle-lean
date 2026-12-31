import Saddle.TraceProductRun

/-!
Theorems 2.3 and 9.1. Bound the infimum over uniform budgets for all pairs
of dimensions. A decision rule observes the finite interaction history.
The first stopping time is determined by the rule on each instance.
-/
noncomputable section
namespace Saddle.PaperCheck
open Saddle Saddle.Oracle Saddle.Oracle.Trace Saddle.Oracle.Trace.Finite
open Saddle.Hard Saddle.Hard.Sample Saddle.Energy MeasureTheory Real
open scoped ENNReal

abbrev Obs (U : Type) := U × ℝ × U
structure Decision (U : Type) where
  ask : List (Obs U) → U
  halt : List (Obs U) → Bool
  out : List (Obs U) → U

variable {U Ω : Type} [MeasurableSpace Ω]

/-- Every length, including histories that do not occur. Most recent record first. -/
def Legal [TopologicalSpace U] (P : Ω → Decision U) :=
  let _ : MeasurableSpace U := borel U
  ∀ n : ℕ, Measurable (fun z : Ω × (Fin n → Obs U) ↦ (P z.1).ask (List.ofFn z.2)) ∧
    Measurable (fun z : Ω × (Fin n → Obs U) ↦ (P z.1).halt (List.ofFn z.2)) ∧
    Measurable (fun z : Ω × (Fin n → Obs U) ↦ (P z.1).out (List.ofFn z.2))

def book (p : Decision U) (O : U → ℝ × U) : ℕ → List (Obs U)
  | 0 => []
  | t+1 =>
    let l := book p O t
    let x := p.ask l
    (x, O x) :: l

def First (p : Decision U) (O : U → ℝ × U) (n : ℕ) :=
  p.halt (book p O n) = true ∧ ∀ j < n, p.halt (book p O j) = false

/-- Auxiliary memory of the deterministic upper construction. -/
def resume (p : Plan U U) : List (Obs U) → Plan U U
  | [] => p
  | a :: l => advance (resume p l) a.2.2

def implement [Zero U] (p : Plan U U) : Decision U where
  ask l := (action (resume p l)).2.2.1
  halt l := (action (resume p l)).1
  out l := (action (resume p l)).2.2.2

theorem on_histories [TopologicalSpace U] {p : Plan U U}
    (hp : Regular (fun _ : Unit ↦ p)) (n : ℕ) :
    Regular (fun v : Fin n → Obs U ↦ resume p (List.ofFn v)) := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero, resume]
    exact hp.pre (f := fun _ ↦ ()) continuous_const
  | succ n ih =>
    simp only [List.ofFn_succ, resume]
    have ht : Continuous (fun (v : Fin (n+1) → Obs U) (i : Fin n) ↦ v i.succ) :=
      continuous_pi fun i ↦ continuous_apply i.succ
    have hh : Continuous (fun v : Fin (n+1) → Obs U ↦ v 0) := continuous_apply 0
    exact advance_reg (ih.pre ht) hh.snd.snd

theorem measurable_implementation [Zero U] [TopologicalSpace U] [SecondCountableTopology U]
    {p : Plan U U} (hp : Regular (fun _ : Unit ↦ p)) :
    Legal (fun _ : Ω ↦ implement p) := by
  let _ : MeasurableSpace U := borel U
  let _ : BorelSpace U := ⟨rfl⟩
  intro n
  have hc := (actions (on_histories hp n)).measurable
  exact ⟨hc.snd.snd.fst.comp measurable_snd, hc.fst.comp measurable_snd,
    hc.snd.snd.snd.comp measurable_snd⟩

theorem first_run [Zero U] (p : Plan U U) (O : U → ℝ × U) :
    let a := implement p
    let v := fun z ↦ (O z).2
    First a O (p.total v) ∧ a.out (book a O (p.total v)) = p.run (fun _ ↦ v) := by
  let a := implement p
  let v : U → U := fun z ↦ (O z).2
  let step := fun t ↦ resume p (book a O t)
  have aux (q : Plan U U) (t : ℕ) (h : step t = q) :
      step (t + q.total v) = .done (q.run (fun _ ↦ v)) ∧
      ∀ j, t ≤ j → j < t + q.total v → (action (step j)).1 = false := by
    induction q generalizing t with
    | done u =>
      simp only [Plan.total, Plan.run, Nat.add_zero]
      exact ⟨h, fun j hj hj' ↦ (not_lt.mpr hj hj').elim⟩
    | ask i x k ih =>
      have hn : step (t+1) = k (v x) := by
        change advance (step t) (O (action (step t)).2.2.1).2 = _
        rw [h]
        rfl
      simp only [Plan.total, Plan.run, ← Nat.add_assoc]
      obtain ⟨hf,hs⟩ := ih _ _ hn
      refine ⟨hf, fun j hj hj' ↦ ?_⟩
      rcases hj.eq_or_lt with rfl | hl
      · rw [h]
        rfl
      · exact hs j hl hj'
  obtain ⟨hf,hs⟩ := aux p 0 rfl
  simp only [Nat.zero_add] at hf hs
  change ((action (step (p.total v))).1 = true ∧ _) ∧
    (action (step (p.total v))).2.2.2 = _
  rw [hf]
  exact ⟨⟨rfl, fun j hj ↦ hs j (Nat.zero_le j) hj⟩, rfl⟩

inductive Target
  | probability
  | mean
  | second

def Goal (σ : Measure Ω) (r : ℝ) (e : Ω → ℝ) : Target → Prop
  | .probability => 2 / 3 ≤ σ.real {ω | e ω ≤ r}
  | .mean => (∫⁻ ω, ENNReal.ofReal (e ω) ∂σ) ≤ ENNReal.ofReal r
  | .second => (∫⁻ ω, ENNReal.ofReal (e ω ^ 2) ∂σ) ≤ ENNReal.ofReal (r ^ 2)

theorem one {σ : Measure Ω} {r : ℝ} {e : Ω → ℝ} {g : Target} (h : Goal σ r e g) :
    Stopping.MeetsOne σ r e := by
  cases g with
  | probability => exact Or.inl h
  | mean => exact Or.inr (Or.inl h)
  | second => exact Or.inr (Or.inr h)

theorem each {σ : Measure Ω} {r : ℝ} {e : Ω → ℝ} (g : Target) (h : AllThree σ r e) :
    Goal σ r e g := by
  cases g
  · exact h.1
  · exact h.2.1
  · exact h.2.2

/-- Ignoring the value component amounts to setting every value on the tape to zero. -/
def Blind (p : Decision U) :=
  ∀ l : List (Obs U), let l' := l.map fun a ↦ (a.1, (0:ℝ), a.2.2)
                      p.ask l = p.ask l' ∧ p.halt l = p.halt l' ∧ p.out l = p.out l'

theorem blind [Zero U] (q : Plan U U) : Blind (implement q) := by
  intro l
  have h : resume q (l.map fun a ↦ (a.1, (0:ℝ), a.2.2)) = resume q l := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons,resume,ih]
  simp only [implement,h,and_self]

abbrev Z (m n : ℕ) := Pair (V m) (V n)
def info {m n : ℕ} {B : Shape} (w : Full (V m) (V n) B) (z : Z m n) :=
  (w.F z.fst z.snd, w.reply z)

/-- A budget is valid in all pairs of dimensions and for all starts.
The independent seed law and the rule precede the instance. N only records a first
stop. It is not information given to the rule. Flags select the stronger oracle,
a pointwise call cap, and seed-independent measurable decisions, respectively. -/
def BudgetsOK (B : Shape) (ε : ℝ) (g : Target) (values cap det : Bool) : Set ℝ :=
  {R | 0 ≤ R ∧ ∀ (m n : ℕ) (u : Z m n),
    ∃ (S : Type) (_ : MeasurableSpace S) (σ : Measure S) (_ : IsProbabilityMeasure σ)
      (P : S → Decision (Z m n)) (N : Full (V m) (V n) B → S → ℕ),
      Legal P ∧ (values = false → ∀ ω, Blind (P ω)) ∧ (det = true → ∀ ω ω', P ω = P ω') ∧
      ∀ w, Measurable (N w) ∧ (∀ᵐ ω ∂σ, First (P ω) (info w) (N w ω)) ∧
        (∫⁻ ω, (N w ω : ℝ≥0∞) ∂σ) ≤ ENNReal.ofReal R ∧
        (cap = true → ∀ ω, First (P ω) (info w) (N w ω) ∧ (N w ω : ℝ) ≤ R) ∧
        ∀ r, SaddleAt w.F r →
          let e := fun ω ↦ distance B.params ((P ω).out (book (P ω) (info w) (N w ω))) r
          Measurable e ∧ Goal σ (ε * distance B.params u r) e g}

def minimax (B : Shape) (ε : ℝ) (g : Target) (values cap det : Bool) :=
  sInf (BudgetsOK B ε g values cap det)

def square {d : ℕ} (a : Decision (Pt d)) : Rules d := ⟨a.ask,a.halt,a.out⟩

theorem same_book {d : ℕ} (p : Decision (Pt d)) (o : Access d) (n : ℕ) :
    (square p).logbook o n = book p o n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Rules.logbook,ih]; rfl

theorem paid {B : Shape} {ε L R : ℝ} {g : Target} {values cap det : Bool}
    (h : SmoothPrice B ε L) (hr : R ∈ BudgetsOK B ε g values cap det) : L ≤ R := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨S,ms,σ,hσ,P,N,hP,_,_,hp⟩ := hr.2 d d 0
  let Q : S → Rules d := fun ω ↦ square (P ω)
  have hh : FiniteHistory Q := hP
  have hs : SmoothSuccess B ε σ Q N := by
    intro w r _ hr'
    obtain ⟨hn,hf,_,_,he⟩ := hp w
    obtain ⟨hm,hg⟩ := he r hr'
    have hfirst : ∀ᵐ ω ∂σ, (Q ω).first (fullInfo w) (N w ω) := by
      refine hf.mono fun ω hω ↦ ?_
      simp only [Rules.first,Q,same_book]
      exact hω
    unfold Succeeds
    dsimp only [Q]
    simp only [same_book]
    exact ⟨hn,hm,hfirst,one hg⟩
  obtain ⟨w,_,hw⟩ := hd S σ Q N ((joint_iff_finite Q).mpr hh) hs
  exact le_of_not_gt fun h' ↦ (not_lt.mpr
    ((hp w).2.2.1.trans (ENNReal.ofReal_le_ofReal h'.le))) hw

open Saddle.Budgets

theorem upper_budget (B : Shape) {ε : ℝ} (he : 0 < ε) (g : Target) (values cap det : Bool) :
    (restarts ε : ℝ) * (12 * Budgets.factor 4 * Full.complexity B) ∈
      BudgetsOK B ε g values cap det := by
  constructor
  · have hf : 0 ≤ Budgets.factor 4 := le_trans zero_le_one (factor_one 4)
    have hc : 0 ≤ Full.complexity B := Real.sqrt_nonneg _
    positivity
  intro m n u
  obtain ⟨p,hp,h⟩ := Joint.upper B he u
  let σ : Measure Unit := Measure.dirac ()
  refine ⟨Unit, inferInstance, σ, inferInstance, fun _ ↦ implement p,
    fun w _ ↦ p.total w.reply, measurable_implementation hp,
    fun _ _ ↦ blind _, fun _ _ _ ↦ rfl, fun w ↦ ?_⟩
  obtain ⟨hf,ho⟩ := first_run p (info w)
  obtain ⟨hε,hN⟩ := h w
  refine ⟨measurable_const,Filter.Eventually.of_forall fun _ ↦ hf,?_,
    fun _ _ ↦ ⟨hf,hN⟩,fun r hr ↦ ⟨measurable_const,?_⟩⟩
  · rw [lintegral_const,measure_univ,mul_one,← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hN
  · apply each
    apply allThree_const σ (Real.sqrt_nonneg _)
    change distance B.params ((implement p).out (book (implement p) (info w)
        (p.total fun z ↦ (info w z).2))) r ≤ _
    rw [ho]
    exact hε r hr

/-- An infimum of uniform budgets, simultaneously for both information models, both
cost conventions, and each of the three randomized accuracy requirements. -/
theorem sharp :
    ∃ K : ℝ, 0 < K ∧ ∀ (B : Shape) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    (ε = 1/2 ∨ 4 ≤ max (max (B.Lx/B.μx) (B.Ly/B.μy)) (B.Lxy / √(B.μx*B.μy))) →
    ∀ (g : Target) (values cap det : Bool),
      ((restarts ε : ℝ) * Full.complexity B) / K ≤ minimax B ε g values cap det ∧
      minimax B ε g values cap det ≤ (restarts ε : ℝ) * (12 * Budgets.factor 4 * Full.complexity B) := by
  obtain ⟨K,hK,h⟩ := sharp_measurable_full
  refine ⟨K,hK,fun B ε he hu hreg g values cap det ↦ ?_⟩
  have hh := upper_budget B he g values cap det
  exact ⟨le_csInf ⟨_,hh⟩ (fun _ hr ↦ paid (h B ε he hu hreg).1 hr),
    csInf_le ⟨0,fun _ hr ↦ hr.1⟩ hh⟩

theorem restarts_both {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1/2) :
    Real.log (1/ε) ≤ (restarts ε : ℝ) ∧ (restarts ε : ℝ) ≤ 4 * Real.log (1/ε) := by
  refine ⟨?_,restart_rate he hu⟩
  rw [restarts,Real.logb]
  apply le_trans _ (Nat.le_ceil _)
  rw [le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  have hl : 0 ≤ Real.log (1/ε) := by linarith [log_half he hu]
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_of_le_one_right hl h2

theorem restarts_half : restarts (1/2) = 1 := by
  have h : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  unfold restarts
  rw [Real.logb,show (1:ℝ)/(1/2) = 2 by norm_num,div_self h]
  simp

end Saddle.PaperCheck
