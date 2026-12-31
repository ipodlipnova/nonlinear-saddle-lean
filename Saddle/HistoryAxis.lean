import Saddle.HistoryMass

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

/-- A single paid information source, with the other objective and G known. -/
def fInfo (w : Instance (V d) (V d) A) : Access d :=
  fun z ↦ (w.f z.fst,pair (w.df z.fst) 0)
def gInfo (w : Instance (V d) (V d) A) : Access d :=
  fun z ↦ (w.g z.snd,pair 0 (w.dg z.snd))

def AxisHistory (A : Params) (α ε : ℝ)
    (access : ∀ {d : ℕ}, Instance (V d) (V d) A → Access d)
    (free : ∀ {d : ℕ}, Instance (V d) (V d) A → Prop) :=
  ∃ (T d : ℕ), √α*(if 4 ≤ α then 2*log (1/ε) else 1) ≤ 512*((T:ℝ)+1) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
      (P : Ω → Rules d) (N : Instance (V d) (V d) A → Ω → ℕ),
      (∀ w r, (∀ x y, w.G x y = 0) → free w → SaddleAt w.objective r →
        Succeeds P σ (access w) (N w) (fun z ↦ distance A z r) (ε*distance A 0 r)) →
      ∃ w, (∀ x y, w.G x y = 0) ∧ free w ∧
        ENNReal.ofReal (((T:ℝ)+1)/32) < ∫⁻ ω, (N w ω : ℝ≥0∞) ∂σ

theorem simulate_axis (w : Full (V d) (V d) B) (p : Rules d) (port : Port (V d))
    (O : Access d) (ho : ∀ z, O z = ((fullInfo w (port.pre z)).1,
      port.post (w.reply (port.pre z)))) (t : ℕ) :
    let l := redo (fun _ a y ↦ (a,port.post y)) p.ask
    l (observations w (port.pre ∘ p.ask ∘ l) t) = p.logbook O t := by
  intro l
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [observations,Rules.logbook]
    unfold l at *
    simp only [redo,Function.comp_apply,ih,ho];rfl

theorem axis_charge (D : Distribution d T B ε) (he : 0 < ε) (port : Port (V d))
    (S : Pt d → Pt d) (P : Ω → Rules d) (N : World d → Ω → ℕ)
    (O : World d → Access d) (ho : ∀ u z, O u z = ((fullInfo (D.w u) (port.pre z)).1,
      port.post ((D.w u).reply (port.pre z))))
    (heq : ∀ u, distance A 0 (S (D.r u)) = distance B.params 0 (D.r u))
    (hle : ∀ u z, distance B.params (port.pre z) (D.r u) ≤ distance A z (S (D.r u)))
    (hs : ∀ u, Succeeds P σ (O u) (N u) (fun z ↦ distance A z (S (D.r u)))
      (ε*distance A 0 (S (D.r u)))) :
    ∃ u, ENNReal.ofReal (((T:ℝ)+1)/32) < ∫⁻ ω, (N u ω : ℝ≥0∞) ∂σ := by
  apply capped_lower P N O (fun u z ↦ distance A z (S (D.r u)))
    (fun u ↦ ε*distance A 0 (S (D.r u))) (fun u ↦ mul_pos he (by rw [heq];exact D.pos u)) hs
  intro p
  let l := redo (fun _ a y ↦ (a,port.post y)) p.ask
  apply (D.failure (port.pre ∘ p.ask ∘ l) (port.pre ∘ p.predict T ∘ l)).trans
  refine measureReal_mono ?_
  intro u hu
  have hh : l (observations (D.w u) (port.pre ∘ p.ask ∘ l) T) = p.logbook (O u) T :=
    simulate_axis (D.w u) p port _ (ho u) T
  simp only [Set.mem_ofPred_eq,heq] at hu ⊢
  change _ < distance B.params (port.pre (p.predict T (l (observations (D.w u)
    (port.pre ∘ p.ask ∘ l) T)))) (D.r u) at hu
  rw [hh] at hu
  exact hu.trans_le (hle u _)
end Sample
end Saddle.Hard
