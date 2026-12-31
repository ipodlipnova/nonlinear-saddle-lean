import Saddle.AlmostSure

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

open Saddle.Hard.Axis
open scoped ENNReal
variable {B : Shape} {A : Params}
variable {Ω : Type} [MeasurableSpace Ω] {σ : Measure Ω} [IsProbabilityMeasure σ]

def Honest (B : Shape) (ε : ℝ) (σ : Measure Ω) (P : Ω → Rules d)
    (N : Full (V d) (V d) B → Ω → ℕ) :=
  ∀ (w : Full (V d) (V d) B) (r : Pt d), SaddleAt w.F r →
    Succeeds P σ (fullInfo w) (N w)
      (fun z ↦ distance B.params z r) (ε*distance B.params 0 r)

def HistoryPrice (B : Shape) (ε price : ℝ) :=
  ∃ d : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
    (P : Ω → Rules d) (N : Full (V d) (V d) B → Ω → ℕ), Honest B ε σ P N →
      ∃ w, ENNReal.ofReal price < ∫⁻ ω, (N w ω : ℝ≥0∞) ∂σ

theorem FinitePrice.history {p : ℝ} (h : FinitePrice B ε p) (he : 0 < ε) :
    HistoryPrice B ε p := by
  obtain ⟨T,d,hb,⟨D⟩⟩ := h
  refine ⟨d,?_⟩
  intro Ω _ σ _ P N hp
  obtain ⟨u,hu⟩ := D.almost he P (fun u ↦ N (D.w u))
      (fun u ↦ hp (D.w u) (D.r u) (D.saddle u).unique.1)
  exact ⟨D.w u,(ENNReal.ofReal_le_ofReal hb).trans_lt hu⟩

theorem history_full : ∃ L : ℝ, 0 < L ∧ ∀ (B : Shape) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    region B → HistoryPrice B ε (Full.complexity B * multiplier B ε / L) := by
  obtain ⟨L,hL,h⟩ := interior_law
  exact ⟨L,hL,fun B ε he hu hc ↦ (h B ε he hu hc).history he⟩

def GInfo (w : Instance (V d) (V d) A) : Access d :=
  fun z ↦ (w.G z.fst z.snd,pair (w.gx z.fst z.snd) (w.gy z.fst z.snd))
def stripInfo (A : Params) (z : Pt d) (a : ℝ × Pt d) : ℝ × Pt d :=
  (a.1 - quad A.μx z.fst + quad A.μy z.snd,Plan.strip (combined A) z a.2)

def Rules.change (p : Rules d) (f : Pt d → ℝ × Pt d → ℝ × Pt d) : Rules d :=
  let map := fun l : History (V d) ↦ l.map (fun x ↦ (x.1,f x.1 x.2))
  ⟨p.ask ∘ map,p.halt ∘ map,p.out ∘ map⟩

theorem Rules.log_change (p : Rules d) (O : Access d) (f : Pt d → ℝ × Pt d → ℝ × Pt d)
    (t : ℕ) :
    ((p.change f).logbook O t).map (fun x ↦ (x.1,f x.1 x.2)) =
      p.logbook (fun z ↦ f z (O z)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Rules.logbook,Rules.logbook,List.map_cons]
    simp only [Rules.change,Function.comp_apply] at ih ⊢
    rw [ih]

omit [IsProbabilityMeasure σ] in
theorem Succeeds.recode {O : Access d} {P : Ω → Rules d} {N : Ω → ℕ} {ρ : Pt d → ℝ} {r : ℝ}
    {f : Pt d → ℝ × Pt d → ℝ × Pt d}
    (h : Succeeds P σ (fun z ↦ f z (O z)) N ρ r) :
    Succeeds (fun ω ↦ (P ω).change f) σ O N ρ r := by
  have he (ω i) : ((P ω).change f).out (((P ω).change f).logbook O i) =
      (P ω).out ((P ω).logbook (fun z ↦ f z (O z)) i) :=
    congrArg (P ω).out ((P ω).log_change O f i)
  have hh (ω i) : ((P ω).change f).halt (((P ω).change f).logbook O i) =
      (P ω).halt ((P ω).logbook (fun z ↦ f z (O z)) i) :=
    congrArg (P ω).halt ((P ω).log_change O f i)
  simp only [Succeeds,Rules.first,he,hh]
  exact h

end Sample
end Saddle.Hard
