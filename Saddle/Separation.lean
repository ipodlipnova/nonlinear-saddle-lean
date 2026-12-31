import Saddle.SaddlePoint

/-! Theorem 2.2. A single program, chosen before seeing the instance, for
the original three oracles and the original weighted accuracy criterion. -/
noncomputable section
namespace Saddle.Oracle.Instance

open Saddle.Energy Saddle.Budgets Real
variable {X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

def bound (A : Params) : Bill :=
  budget (factor 4) (A.Lf/A.μx-1) (A.Lg/A.μy-1)
    (3 * target (A.Lxx/A.μx) (A.Lyy/A.μy) (A.Lxy/√(A.μx*A.μy))) (price 0) (price 1) (price 2)

theorem coordinates (A : Params) :
    bound A 0 = factor 4 * √(A.Lf/A.μx) ∧
    bound A 1 = factor 4 * √(A.Lg/A.μy) ∧
    bound A 2 = 3 * factor 4 * originalTarget A.μx A.μy A.Lxx A.Lyy A.Lxy := by
  have hw (x : ℝ) : weight (x-1) = √x := by unfold weight; rw [show 1+(x-1)=x by ring]
  simp [bound, budget, scale, price, hw, unnormalize A.Lxy A.hx A.hy A.hxx A.hyy]
  ring

theorem solve (A : Params) {ε : ℝ} (hε : 0 < ε) (u : Pair X Y) :
    Gets (raw X Y A) (scale (restarts ε) (bound A)) fun w z ↦
      ∀ r, SaddleAt w.objective r → distance A z r ≤ ε * distance A u r := by
  apply (((link A).uniform (p A) (q A)).accuracy hε (toScaled A u)).map (fromScaled A)
  intro w v hv z hz
  obtain ⟨r, hr⟩ := (link A).root (p A) (q A) w
  rw [(w.strict r hr).unique.2 z hz]
  exact distance_original A u v r (hv r hr)

/-- All constants are public. The quantifier order rules out a different
program for each instance or for each of the three bounds. -/
theorem simultaneous (A : Params) {ε : ℝ} (hε : 0 < ε) (u : Pair X Y) :
    ∃ program : Plan (Pair X Y) (Pair X Y), ∀ w : Instance X Y A,
      let o := oracle A w
      let z := program.run o
      (∀ r, SaddleAt w.objective r → distance A z r ≤ ε * distance A u r) ∧
      (program.count o 0 : ℝ) ≤ restarts ε * (factor 4 * √(A.Lf/A.μx)) ∧
      (program.count o 1 : ℝ) ≤ restarts ε * (factor 4 * √(A.Lg/A.μy)) ∧
      (program.count o 2 : ℝ) ≤ restarts ε *
        (3 * factor 4 * originalTarget A.μx A.μy A.Lxx A.Lyy A.Lxy) := by
  obtain ⟨program,h⟩ := solve A hε u
  obtain ⟨h0,h1,h2⟩ := coordinates A
  refine ⟨program, fun w ↦ ?_⟩
  obtain ⟨he,hc⟩ := h w
  simp only [scale] at hc
  rw [← h0, ← h1, ← h2]
  exact ⟨he,hc 0,hc 1,hc 2⟩

theorem restart_half : restarts (1/2) = 1 := by
  norm_num [restarts, Real.logb_self_eq_one]

theorem halving (A : Params) (u : Pair X Y) :
    ∃ program : Plan (Pair X Y) (Pair X Y), ∀ w : Instance X Y A,
      let o := oracle A w
      let z := program.run o
      (∀ r, SaddleAt w.objective r → distance A z r ≤ 1/2 * distance A u r) ∧
      (program.count o 0 : ℝ) ≤ factor 4 * √(A.Lf/A.μx) ∧
      (program.count o 1 : ℝ) ≤ factor 4 * √(A.Lg/A.μy) ∧
      (program.count o 2 : ℝ) ≤ 3 * factor 4 *
        originalTarget A.μx A.μy A.Lxx A.Lyy A.Lxy := by
  simpa only [restart_half, Nat.cast_one, one_mul] using
    simultaneous A (by norm_num : (0:ℝ) < 1/2) u

end Saddle.Oracle.Instance
