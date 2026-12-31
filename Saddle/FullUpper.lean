import Saddle.FullField

/-! The upper bound of Theorem 2.3, including the total number of full oracle calls. -/
noncomputable section
namespace Saddle.Oracle.Full

open Saddle.Energy Saddle.Budgets Saddle.Normalization Saddle.Comparison Real
variable {X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

def complexity (B : Shape) :=
  full (B.Lx/B.μx) (B.Ly/B.μy) (B.Lxy / √(B.μx*B.μy))

def coeff (B : Shape) :=
  3 * target (B.Lx/B.μx-1) (B.Ly/B.μy-1) (B.Lxy/√(B.μx*B.μy))

theorem coeff_le (B : Shape) : coeff B ≤ 12 * complexity B := by
  have hx := sub_nonneg.mpr ((one_le_div B.hx).mpr B.hLx)
  have hy := sub_nonneg.mpr ((one_le_div B.hy).mpr B.hLy)
  have h := (equivalent hx hy (div_nonneg B.hxy (sqrt_nonneg (B.μx*B.μy)))).2
  rw [show 1+(B.Lx/B.μx-1) = B.Lx/B.μx by ring,
    show 1+(B.Ly/B.μy-1) = B.Ly/B.μy by ring] at h
  unfold coeff complexity
  linarith only [h]

theorem saddle_exists {B : Shape} (w : Full X Y B) : ∃! r, SaddleAt w.F r := by
  obtain ⟨r, hr⟩ := (link B).root (Term.zero (oracle B) X) (Term.zero (oracle B) Y) w
  exact ⟨fromScaled B.params r,(w.strict r hr).unique⟩

theorem solve (B : Shape) {ε : ℝ} (hε : 0 < ε) (u : Pair X Y) :
    Gets (oracle B) (scale (restarts ε) (budget (factor 4) 0 0 (coeff B) 0 0 (price 2)))
      fun w z ↦ ∀ r, SaddleAt w.F r →
        distance B.params z r ≤ ε * distance B.params u r := by
  have h := (link B).uniform (Term.zero (oracle B) X) (Term.zero (oracle B) Y)
  apply (h.accuracy hε (toScaled B.params u)).map (fromScaled B.params)
  intro w v hv z hz
  obtain ⟨r,hr⟩ := (link B).root (Term.zero (oracle B) X) (Term.zero (oracle B) Y) w
  rw [(w.strict r hr).unique.2 z hz]
  exact distance_original B.params u v r (hv r hr)

/-- The label of a query is ignored. Every query is counted, and only the
joint gradient of the full objective is supplied to the program. -/
theorem upper (B : Shape) {ε : ℝ} (hε : 0 < ε) (u : Pair X Y) :
    ∃ program : Plan (Pair X Y) (Pair X Y), ∀ w : Full X Y B,
      let z := program.run (fun _ ↦ w.reply)
      (∀ r, SaddleAt w.F r → distance B.params z r ≤ ε * distance B.params u r) ∧
      (program.total w.reply : ℝ) ≤ restarts ε * (12 * factor 4 * complexity B) := by
  obtain ⟨program,h⟩ := solve B hε u
  refine ⟨program, fun w ↦ ⟨(h w).1, ?_⟩⟩
  rw [Plan.total_eq, Nat.cast_sum]
  apply le_trans (Finset.sum_le_sum (fun i _ ↦ (h w).2 i))
  rw [Fin.sum_univ_three]
  simp [scale,budget,price]
  have h1 := mul_le_mul_of_nonneg_left (coeff_le B) (zero_le_one.trans (factor_one 4))
  exact mul_le_mul_of_nonneg_left (h1.trans_eq (by ring)) (Nat.cast_nonneg _)

theorem halving (B : Shape) (u : Pair X Y) :
    ∃ program : Plan (Pair X Y) (Pair X Y), ∀ w : Full X Y B,
      let z := program.run (fun _ ↦ w.reply)
      (∀ r, SaddleAt w.F r → distance B.params z r ≤ 1/2 * distance B.params u r) ∧
      (program.total w.reply : ℝ) ≤ 12 * factor 4 * complexity B := by
  simpa only [Instance.restart_half, Nat.cast_one, one_mul] using
    upper B (by norm_num : (0:ℝ) < 1/2) u

/-- Corollary 2.6. L bounds the full function's three block constants. -/
theorem common_bound (B : Shape) {L : ℝ} (hx : B.Lx ≤ L) (hy : B.Ly ≤ L)
    (hc : B.Lxy ≤ L) (u : Pair X Y) :
    ∃ program : Plan (Pair X Y) (Pair X Y), ∀ w : Full X Y B,
      let z := program.run (fun _ ↦ w.reply)
      (∀ r, SaddleAt w.F r → distance B.params z r ≤ 1/2 * distance B.params u r) ∧
      (program.total w.reply : ℝ) ≤
        (24 * √2 * factor 4) * L / √(B.μx * B.μy) := by
  obtain ⟨program,h⟩ := halving B u
  have he : complexity B ≤ 2*√2*L/√(B.μx*B.μy) :=
    common_original B.hx B.hy B.hLx B.hLy B.hxy hx hy hc
  have hn := zero_le_one.trans (factor_one 4)
  refine ⟨program, fun w ↦ ⟨(h w).1, (h w).2.trans ?_⟩⟩
  apply (mul_le_mul_of_nonneg_left he (show 0 ≤ 12*factor 4 by positivity)).trans_eq
  ring

end Saddle.Oracle.Full
