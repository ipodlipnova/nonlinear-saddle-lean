import Saddle.ObjectivePrice

/-!
# Unrestricted deterministic decisions in Theorem 2.3(b)

The state may contain the entire labelled transcript. No sigma-algebra or
regularity hypothesis is imposed on the state, the decisions, or the updates.
The method stops after finitely many calls on each of the relevant instances.
-/

noncomputable section
namespace Saddle.Hard.Sample.Multi
open Real MeasureTheory Saddle.Hard.Axis Saddle.Resisting Saddle.Oracle Saddle.Simulation
open Saddle.Oracle.Trace
open scoped ENNReal

/-- The query includes the oracle label. An update can use the entire current state. -/
structure Pure (S : Type) (d : ℕ) where
  initial : S
  halt : S → Bool
  label : S → Oracle.Id
  ask : S → Pt d
  update : S → ℝ × Pt d → S
  out : S → Pt d

namespace Pure
variable {S : Type} {d : ℕ} (p : Pure S d) (j : Oracle.Id) (o aux : Feed d)

def step (s : S) := p.update s (o (p.label s) (p.ask s))

/-- A terminating run, with only calls of label j included in its counter. -/
inductive Run : S → ℕ → Pt d → Prop
  | stop {s} (h : p.halt s = true) : Run s 0 (p.out s)
  | ask {s n z} (h : p.halt s = false) (rest : Run (p.step o s) n z) :
      Run s ((if p.label s = j then 1 else 0) + n) z

def ready (s : S) := p.halt s = true ∨ p.label s = j

/-- Skip precisely the free queries that precede the next paid query or stop. -/
inductive Skip : S → S → Prop
  | here {s} (hr : p.ready j s) : Skip s s
  | later {s t} (hr : ¬ p.ready j s) (h : Skip (p.step aux s) t) : Skip s t

def seek (s : S) : S := by
  classical
  exact if h : ∃ t, p.Skip j aux s t then h.choose else p.initial

def replay : History (V d) → S
  | [] => p.seek j aux p.initial
  | a :: l => p.seek j aux (p.update (replay l) a.2)

def single : Rules d where
  ask := p.ask ∘ p.replay j aux
  halt := p.halt ∘ p.replay j aux
  out := p.out ∘ p.replay j aux

variable {p j aux o}

theorem Skip.unique {s t u : S} (h : p.Skip j aux s t) (h' : p.Skip j aux s u) :
    t = u := by
  induction h with
  | here hr =>
    cases h' with
    | here => rfl
    | later hn _ => exact (hn hr).elim
  | later hn _ ih =>
    cases h' with
    | here hr => exact (hn hr).elim
    | later _ rest => exact ih rest

theorem Skip.exact {s t : S} (h : p.Skip j aux s t) : p.seek j aux s = t := by
  classical
  have he : ∃ y, p.Skip j aux s y := ⟨t, h⟩
  rw [seek, dif_pos he]
  exact he.choose_spec.unique h

theorem seek_free {s : S} (hn : ¬ p.ready j s) :
    p.seek j aux s = p.seek j aux (p.step aux s) := by
  classical
  by_cases h : ∃ t, p.Skip j aux (p.step aux s) t
  · exact (Skip.later hn h.choose_spec).exact.trans h.choose_spec.exact.symm
  have he : ¬ ∃ t, p.Skip j aux s t := by
    rintro ⟨t, ht⟩
    cases ht with
    | here hr => exact hn hr
    | later _ rest => exact h ⟨_, rest⟩
  simp only [seek, dif_neg he, dif_neg h]

theorem follows {s : S} {n : ℕ} {z : Pt d} (he : ∀ i, i ≠ j → o i = aux i)
    (h : p.Run j o s n z) (k : ℕ)
    (hk : p.replay j aux ((p.single j aux).logbook (o j) k) = p.seek j aux s) :
    From (p.single j aux) (o j) k n z := by
  induction h generalizing k with
  | @stop s hs =>
    rw [(Skip.here (aux := aux) (Or.inl hs : p.ready j s)).exact] at hk
    refine ⟨?_, ?_, by intros; omega⟩ <;>
      simp only [Nat.add_zero, single, Function.comp_apply] at hk ⊢
    · rw [hk]
      exact hs
    · rw [hk]
  | @ask s n z hs _ ih =>
    by_cases hj : p.label s = j
    · rw [(Skip.here (aux := aux) (Or.inr hj : p.ready j s)).exact] at hk
      have hh : (p.single j aux).halt ((p.single j aux).logbook (o j) k) = false :=
        (congrArg p.halt hk).trans hs
      have hk' : p.replay j aux ((p.single j aux).logbook (o j) (k + 1)) =
          p.seek j aux (p.step o s) := by
        rw [Rules.logbook]
        dsimp only [single, Function.comp_apply, replay] at hk ⊢
        rw [hk, step, hj]
      obtain ⟨h₁, h₂, h₃⟩ := ih (k + 1) hk'
      rw [if_pos hj]
      unfold From
      rw [← add_assoc]
      refine ⟨h₁, h₂, ?_⟩
      intro i hi hu
      rcases hi.eq_or_lt with rfl | hlt
      · exact hh
      · exact h₃ i hlt hu
    · have hq : p.step o s = p.step aux s := by
        unfold step
        rw [he _ hj]
      rw [seek_free (s := s) (by simp [ready, hs, hj]), ← hq] at hk
      rw [if_neg hj, zero_add]
      exact ih k hk

theorem simulation {n : ℕ} {z : Pt d} (he : ∀ i, i ≠ j → o i = aux i)
    (h : p.Run j o p.initial n z) :
    let q := p.single j aux
    q.first (o j) n ∧ q.out (q.logbook (o j) n) = z := by
  obtain ⟨h₁, h₂, h₃⟩ := follows he h 0 rfl
  rw [zero_add] at h₁ h₂ h₃
  exact ⟨⟨h₁, fun i hi ↦ h₃ i (Nat.zero_le _) hi⟩, h₂⟩

end Pure

/-- An unrestricted deterministic method must pay more than the stated amount
on some hard instance. The dimension precedes the method in the quantifier order. -/
def PurePrice (A : Params) (j : Oracle.Id) (ε price : ℝ)
    (hard : ∀ {d : ℕ}, Instance (V d) (V d) A → Prop) :=
  ∃ d : ℕ, ∀ (S : Type) (p : Pure S d),
    (∀ w r, hard w → SaddleAt w.objective r →
      ∃ n z, p.Run j (info w) p.initial n z ∧ distance A z r ≤ ε * distance A 0 r) →
    ∃ w, hard w ∧ ∃ n z, p.Run j (info w) p.initial n z ∧ price < (n : ℝ)

theorem pure_axis {A : Params} {j : Oracle.Id} {κ ε : ℝ}
    {free : ∀ {d : ℕ}, Instance (V d) (V d) A → Prop}
    (hfree : ∀ {d : ℕ} (w : Instance (V d) (V d) A), (∀ x y, w.G x y = 0) →
      free w → ∀ i, i ≠ j → info w i = known A i)
    (h : AxisHistory A κ ε (fun w ↦ info w j) free) :
    PurePrice A j ε (objectiveRate κ ε) (fun w ↦ (∀ x y, w.G x y = 0) ∧ free w) := by
  obtain ⟨T, d, hT, hh⟩ := h
  refine ⟨d, ?_⟩
  intro S p hp
  let q := p.single j (known A)
  let σ : Measure Unit := Measure.dirac ()
  have hs (w : Instance (V d) (V d) A) (r : Pt d) (h0 : ∀ x y, w.G x y = 0)
      (hf : free w) (hr : SaddleAt w.objective r) :
      Succeeds (fun _ ↦ q) σ (info w j) (fun _ ↦ q.index (info w j))
        (fun z ↦ distance A z r) (ε * distance A 0 r) := by
    obtain ⟨n, z, hn, hz⟩ := hp w r ⟨h0, hf⟩ hr
    obtain ⟨ht, hout⟩ := Pure.simulation (hfree w h0 hf) hn
    have hn' : q.index (info w j) = n := Rules.index_unique ht
    rw [hn']
    refine ⟨measurable_const, measurable_const, Filter.Eventually.of_forall (fun _ ↦ ht), ?_⟩
    have he : distance A (q.out (q.logbook (info w j) n)) r ≤ ε * distance A 0 r := by
      rw [show q.out (q.logbook (info w j) n) = z from hout]
      exact hz
    exact Or.inl (allThree_const σ (sqrt_nonneg _) he).1
  obtain ⟨w, h0, hf, hw⟩ := hh Unit σ (fun _ ↦ q) (fun w _ ↦ q.index (info w j)) hs
  obtain ⟨r, hr, _⟩ := w.saddle_exists
  obtain ⟨n, z, hn, _⟩ := hp w r ⟨h0, hf⟩ hr
  have hn' : q.index (info w j) = n := Rules.index_unique (Pure.simulation (hfree w h0 hf) hn).1
  rw [hn', lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_natCast] at hw
  refine ⟨w, ⟨h0, hf⟩, n, z, hn, lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_ofReal_iff'.mp hw).1⟩
  unfold objectiveRate
  linarith only [hT]

/-- Part (b) for arbitrary deterministic decisions with f as the paid objective. -/
theorem pure_f_rate (A : Params) (ε : ℝ) (he : 0 < ε) (hu : ε ≤ 1 / 2) :
    PurePrice A 0 ε (objectiveRate (A.Lf / A.μx) ε)
      (fun w ↦ (∀ x y, w.G x y = 0) ∧ w.g = quad A.μy ∧ InfDiff w.f) := by
  refine pure_axis ?_ (smooth_f A he hu)
  intro d w h0 hf i hi
  fin_cases i
  · exact (hi rfl).elim
  · exact fixed_g hf.1
  · exact fixed_G h0

/-- Part (b) for arbitrary deterministic decisions with g as the paid objective. -/
theorem pure_g_rate (A : Params) (ε : ℝ) (he : 0 < ε) (hu : ε ≤ 1 / 2) :
    PurePrice A 1 ε (objectiveRate (A.Lg / A.μy) ε)
      (fun w ↦ (∀ x y, w.G x y = 0) ∧ w.f = quad A.μx ∧ InfDiff w.g) := by
  refine pure_axis ?_ (smooth_g A he hu)
  intro d w h0 hg i hi
  fin_cases i
  · exact fixed_f hg.1
  · exact (hi rfl).elim
  · exact fixed_G h0

end Saddle.Hard.Sample.Multi
