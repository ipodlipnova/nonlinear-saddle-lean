import Saddle.TraceExecute
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Saddle.Hard.Axis Saddle.Resisting Saddle.Oracle Saddle.Simulation
open Saddle.Oracle.Trace
open scoped ENNReal
variable {d : ℕ} {S T Ω : Type} [TopologicalSpace S] [TopologicalSpace T] [MeasurableSpace Ω]
variable {A : Params} {B : Shape} {σ : Measure Ω} [IsProbabilityMeasure σ]

namespace Tape

/-- A public list of labels for *every* path, including impossible answers. -/
inductive Fixed {U V : Type} : Plan U V → List Oracle.Id → Prop
  | done {v : V} : Fixed (.done v) []
  | ask {i : Oracle.Id} {z : U} {k : U → Plan U V} {l}
      (h : ∀ u, Fixed (k u) l) : Fixed (.ask i z k) (i::l)

theorem schedule {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    {p : S → Plan U V} (hp : Regular p) : ∃ l, ∀ a, Fixed (p a) l := by
  induction hp with
  | done f hf => exact ⟨[],fun _ ↦ .done⟩
  | ask i z k hz _ ih =>
    obtain ⟨l,h⟩ := ih
    exact ⟨i::l,fun a ↦ .ask fun u ↦ h (a,u)⟩

theorem Fixed.count {U V : Type} {q : Plan U V} {l : List Oracle.Id}
    (h : Fixed q l) (o : Reply U) (i : Oracle.Id) : q.count o i = l.count i := by
  induction h with
  | done => rfl
  | @ask j z k l _ ih =>
    by_cases hj : i = j
    · subst j; simp [Plan.count,ih,add_comm]
    · simp [Plan.count,hj,Ne.symm hj,ih]

theorem Fixed.total {U V : Type} {q : Plan U V} {l : List Oracle.Id}
    (h : Fixed q l) (o : U → U) : q.total o = l.length := by
  induction h with
  | done => rfl
  | ask _ ih => simp [Plan.total,ih,add_comm]

theorem Fixed.stage {q : Tree (V d)} {l : List Oracle.Id} (h : Fixed q l)
    (t : ℕ) (v : ℕ → Pt d) : Fixed (after q t v) (l.drop t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    change Fixed (step (v t) (after q t v)) _
    rw [← List.drop_drop (i := 1) (j := t)]
    generalize after q t v = b, l.drop t = k at *
    cases ih with
    | done => exact .done
    | ask he => exact he _

theorem Fixed.stop {q : Tree (V d)} {l : List Oracle.Id} (h : Fixed q l)
    (t : ℕ) (v : ℕ → Pt d) : halted (after q t v) = true ↔ l.length ≤ t := by
  have he := h.stage t v
  rw [← Nat.sub_eq_zero_iff_le,← List.length_drop]
  generalize after q t v = b, l.drop t = k at *
  cases he <;> simp [halted]

end Tape

open Saddle.Budgets Tape
namespace Multi

theorem paper_separate (A : Params) {ε : ℝ} (hε : 0 < ε) (u : Pt d) :
    ∃ (l : List Oracle.Id) (p : Tree (V d)) (h : Regular (fun _ : Unit ↦ p)),
      Fixed p l ∧
      (∀ t v, halted (after p t v) = true ↔ l.length ≤ t) ∧
      (l.count 0 : ℝ) ≤ restarts ε * (Budgets.factor 4 * √(A.Lf/A.μx)) ∧
      (l.count 1 : ℝ) ≤ restarts ε * (Budgets.factor 4 * √(A.Lg/A.μy)) ∧
      (l.count 2 : ℝ) ≤ restarts ε *
        (3*Budgets.factor 4 * originalTarget A.μx A.μy A.Lxx A.Lyy A.Lxy) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
        (w : Instance (V d) (V d) A) (r : Pt d), SaddleAt w.objective r →
      ∃ z, distance A z r ≤ ε * distance A u r ∧
        AllThree σ (ε*distance A u r) (fun _ ↦ distance A z r) ∧
        ∀ (ω : Ω) (i : Oracle.Id), Finishes (compile Ω h) i (info w) (start ω) (l.count i) z := by
  obtain ⟨p,hp,h⟩ := Separate.simultaneous A hε u
  obtain ⟨l,hl⟩ := schedule hp
  have hf : Fixed p l := hl ()
  have first : Nonempty (Instance (V d) (V d) A) := by
    exact ⟨loosen (translated (combined A) 0)⟩
  obtain ⟨w₀⟩ := first
  obtain ⟨_,h0,h1,h2⟩ := h w₀
  simp only [hf.count] at h0 h1 h2
  refine ⟨l,p,hp,hf,hf.stop,h0,h1,h2,?_⟩
  intro Ω _ σ _ w r hr
  have he := (h w).1 r hr
  refine ⟨_,he, allThree_const σ (sqrt_nonneg _) he,?_⟩
  intro ω i
  rw [← hf.count (Instance.oracle A w)]
  exact execute hp w ω i

end Multi

end Saddle.Hard.Sample

