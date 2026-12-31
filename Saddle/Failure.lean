import Saddle.Resisting
import Saddle.Chain

/-! Composition of the projection argument with the actual nonlinear profile. -/
noncomputable section
namespace Saddle.Failure
open Saddle.Chain
open Saddle.Resisting
open Real

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A zero-chain with the stated saddle profile defeats all deterministic methods
at the prescribed budget. No restriction is imposed on queries or postprocessing. -/
theorem nonlinear {n ε : ℝ} (hn : 16 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/2)
    {r : ℕ} (hr : 0 < r) :
    let T := budget n ε r
    let d := r * blocks n ε + 1
    let w := height (ratio n) r
    ∀ (f : Point (Vec d) → ℝ) (H : Point (Vec d) → Point (Vec d))
      (ask out : History (Vec d) → Point (Vec d)),
      Saddle.Resisting.Chain H (coordPrefix d) T →
      ∀ p : Point (Vec d), (∀ i : Fin d, p.fst i = w i.val) →
        (∀ i : Fin d, p.snd i = w i.val) →
          n * r * log (1/ε) / 8 < (T : ℝ) + 1 ∧
          ∃ R, ε * ‖rotate R p‖ < ‖out (history f H ask R T) - rotate R p‖ := by
  intro T d w f H ask out hc p hx hy
  obtain ⟨_,hT,hbudget,htail⟩ := hidden_tail hn he he' hr
  refine ⟨hbudget, relative_failure T (hT.trans (Nat.le_succ _)) f H ask out hc
    p w w hx hy ε he.le ?_⟩
  have hp := mul_nonneg (sq_nonneg ε)
    (Finset.sum_nonneg (s := Finset.range d) (fun i _ ↦ sq_nonneg (w i)))
  linarith only [htail,hp]

end Saddle.Failure
