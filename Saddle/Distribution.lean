import Saddle.Embedding

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}


open scoped ENNReal
def baseline (z : Pt d) := ‖z.fst‖^2 - ‖z.snd‖^2
def answer (F : Pt d → ℝ) (z : Pt d) : ℝ × Pt d :=
  (F z,pair (gradient F z).fst (-(gradient F z).snd))
def localize (A H η : ℝ) (f : Pt (m+1) → ℝ) (u : World d) (z : Pt d) :=
  baseline z + cutoff A H (‖z‖^2)*stage (cutoff η H) f m (readAt m u z)
def pretend (A H η : ℝ) (f : Pt (m+1) → ℝ) (k : ℕ) (u : World d) (z : Pt d) :=
  baseline z + cutoff A H (‖z‖^2)*stage (cutoff η H) f m (cut (k+1) (readAt m u z))
def radius (A H : ℝ) := √(A^2*exp (2*H))

variable {A H : ℝ}
theorem nearby (ha : 0 < A) (hh : 0 < H) (hη : 0 < η) (hm : m+1 ≤ d) (hk : k < m)
    (f : Pt (m+1) → ℝ) (u : World d) (z : Pt d)
    (hz : hidden m k u (guard (radius A H) z) < η^2) :
    pretend A H η f k u =ᶠ[𝓝 z] localize A H η f u := by
  by_cases h : ‖z‖ ≤ radius A H
  · rw [guard,if_pos h] at hz
    filter_upwards [(hidden_cont u).continuousAt.eventually (gt_mem_nhds hz)] with y hy
    have hc : mass k (readAt m u y) < η^2 := by rw [read_mass hm];exact hy
    rw [pretend,localize,local_tail (fun _ h ↦ inside hη hh h.le) f hk _ hc]
  · have hb := lt_of_not_ge h
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hb)] with y hy
    have hy' : radius A H < ‖y‖ := hy
    have ho := outside ha hh ((Real.sqrt_lt' ((sqrt_nonneg _).trans_lt hy')).mp hy').le
    rw [pretend,localize,ho,zero_mul,zero_mul]

def protocol (ha : 0 < A) (hh : 0 < H) (hη : 0 < η)
    (hm : m+1 ≤ d) (hT : T ≤ m) (f : Pt (m+1) → ℝ) :
    SimulationData d m T η (radius A H) where
  actual u := answer (localize A H η f u)
  virtual k u := answer (pretend A H η f k u)
  determined k _ u v h z := by
    have hs : pretend A H η f k u = pretend A H η f k v := by
      funext y
      rw [pretend,pretend,read_known _ _ h]
    rw [hs]
  exact_reply k hk u z hz := by
    have he := nearby ha hh hη hm (hk.trans_le hT) f u z hz
    rw [answer,answer,he.eq_of_nhds,he.gradient_eq]

def error (A H η : ℝ) (f : Pt (m+1) → ℝ) (p : Pt (m+1)) (T : ℕ)
    (ask out : History (V d) → Pt d) (u : World d) :=
  errorOf T (fun v ↦ answer (localize A H η f v)) (fun v ↦ plant v p) ask out u

/-- Finite distribution, independent of the method. No sampling, transcript or
probability hypothesis. Analytic admissibility and stationarity are separate claims. -/
theorem finite_family (ha : 0 < A) (hh : 0 < H) (hη : 0 < η)
    (hT : T ≤ m) (he : 0 < ε) (hu : ε ≤ 1/2)
    (f : Pt (m+1) → ℝ) (p : Pt (m+1)) (hr : 0 < ‖p‖)
    (ht : 2*ε^2*‖p‖^2 < mass (2*T) p) :
    ∃ d : ℕ, m+1 ≤ d ∧ ∀ ask out : History (V d) → Pt d,
      99/100 ≤ (law d).real {u | 11/10*(ε*‖p‖) < error A H η f p T ask out u} := by
  obtain ⟨d,hd,hk,hb⟩ := finite_dimension m T (radius A H) η (ε/2)
  refine ⟨d,hd,?_⟩
  intro ask out
  exact (protocol ha hh hη hd hT f).failure ask out (target_of_tail hd ht)
    (by omega) hd hk hη (sqrt_nonneg _) he hu hr hb

variable {Ω : Type} [MeasurableSpace Ω] {σ : Measure Ω} [IsProbabilityMeasure σ]

/-- Seed-dependent algorithms, including random stopping, on the finite family. -/
theorem mean_cost (ha : 0 < A) (hh : 0 < H) (hη : 0 < η)
    (hT : T ≤ m) (he : 0 < ε) (hu : ε ≤ 1/2)
    (f : Pt (m+1) → ℝ) (p : Pt (m+1)) (hr : 0 < ‖p‖)
    (ht : 2*ε^2*‖p‖^2 < mass (2*T) p) :
    ∃ d : ℕ, m+1 ≤ d ∧ ∀ (ask out : Ω → History (V d) → Pt d)
      (e : World d × Ω → ℝ) (N : World d × Ω → ℕ),
      let capped := fun z : World d × Ω ↦ error A H η f p T (ask z.2) (out z.2) z.1
      Measurable e → Measurable capped → Measurable N →
      (∀ z, N z ≤ T → capped z = e z) →
      (∀ u, Stopping.MeetsOne σ (ε*‖p‖) (fun ω ↦ e (u,ω))) →
      ∃ u, ENNReal.ofReal (((T:ℝ)+1)/32) < ∫⁻ ω, (N (u,ω) : ℝ≥0∞) ∂σ := by
  obtain ⟨d,hd,h⟩ := finite_family ha hh hη hT he hu f p hr ht
  refine ⟨d,hd,?_⟩
  intro ask out e N cap hm hc hn heq hg
  exact Stopping.expected_lower (μ:=law d) (r:=fun _ ↦ ε*‖p‖) measurable_const
    (fun _ ↦ mul_pos he hr) hm hc hn (fun ω ↦ h (ask ω) (out ω)) heq hg

end Sample
end Saddle.Hard
