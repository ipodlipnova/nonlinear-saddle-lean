import Saddle.Costed
import Saddle.Energy

/-! The link between the normalized solver and the asymmetric step in the paper. -/
noncomputable section
namespace Saddle.Bridge
open Real Saddle.Energy Saddle.Residual Saddle.Weights Saddle.Costed
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Diagonal scaling by the square root of the inner metric. -/
def encode (A B : ℝ) (x : X) (y : Y) : Pair X Y :=
  WithLp.toLp 2 (√(B/A) • x, √B • y)

def decode (A B : ℝ) (z : Pair X Y) : Pair X Y :=
  WithLp.toLp 2 ((√(B/A))⁻¹ • z.fst, (√B)⁻¹ • z.snd)

def reply (A B : ℝ) (r dx : X) (d dy : Y) : Pair X Y :=
  WithLp.toLp 2 (√(A/B) • (A⁻¹ • r + (B/A) • dx), √(B⁻¹) • (d + B • dy))

variable {A B : ℝ}
theorem reconstruct (hA : 0 < A) (hB : 0 < B) (v : Pair X Y) :
    encode A B (decode A B v).fst (decode A B v).snd = v := by
  have ha : √(B/A) ≠ 0 := by positivity
  have hb : √B ≠ 0 := by positivity
  simp [encode, decode, smul_smul, ha, hb]
  rfl

theorem center_norm (hA : 0 < A) (hB : 0 < B) (x u : X) (y h : Y) :
    ‖encode A B x y - encode A B u h‖ =
      √(B/A * ‖x-u‖^2 + B*‖y-h‖^2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  change √(‖√(B/A) • x - √(B/A) • u‖^2 + ‖√B • y - √B • h‖^2) = _
  rw [← smul_sub, ← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, sq_sqrt hB.le, sq_sqrt (by positivity)]

theorem response_norm (hA : 0 < A) (hB : 0 < B) (r dx : X) (d dy : Y) :
    ‖reply A B r dx d dy‖ =
      √(A/B * ‖A⁻¹ • r + (B/A) • dx‖^2 + B⁻¹ * ‖d + B • dy‖^2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  change √(‖√(A/B) • (A⁻¹ • r + (B/A) • dx)‖^2 + ‖√(B⁻¹) • (d + B • dy)‖^2) = _
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
    sq_abs, sq_sqrt (by positivity), sq_sqrt (by positivity)]

/-- The subroutine solves the weighted stopping test with the same per-oracle count.
The equation for the transformed field is required pointwise. -/
theorem inner_step [CompleteSpace X] [CompleteSpace Y] {H W : ℝ} {w : ℕ → ℝ}
    (hA : 0 < A) (hB : 0 < B)
    (C : Fin 3 → Pair X Y → Pair X Y) (L : Fin 3 → ℝ) (half : Half (Pair X Y))
    (calls : ℝ → Pair X Y → Ids → Pair X Y → ℕ) (a : Fin 3)
    (I : Ids) (β : Pair X Y) (u : X) (h : Y) (r : Pair X Y → X) (d : Pair X Y → Y)
    (model : ∀ v, let z := decode A B v
      op C 1 β I v = reply A B (r z) (z.fst-u) (d z) (z.snd-h))
    (hm : Mono C) (hl : Lip C L) (hc : Contracts C half)
    (hw : Envelope W w) (hW : 1 ≤ W) (hH : 1 ≤ H)
    (bound : ∀ j b v, (calls (2^j) b (active L I j) v : ℝ) ≤ H*w j) :
    let center := encode A B u h
    let z := decode A B (solve C L half (fuel L) 1 β I center)
    Energy.Residual B A (r z) (z.fst-u) (d z) (z.snd-h) ∧
      (spent C L half calls a (fuel L) 1 β I center : ℝ) ≤ 79 * H * W := by
  intro center z
  let v := solve C L half (fuel L) 1 β I center
  obtain ⟨he,hcost⟩ :=
    residual_and_calls C L half calls a I hm hl hc hw hW hH bound β center
  refine ⟨(residual_iff hA hB).mp ?_, hcost⟩
  have hh : ‖v-center‖ = √(B/A * ‖z.fst-u‖^2 + B * ‖z.snd-h‖^2) := by
    have e := center_norm hA hB z.fst u z.snd h
    rw [show encode A B z.fst z.snd = v from reconstruct hA hB v] at e
    exact e
  rw [model v, hh, response_norm hA hB] at he
  simpa only [one_div, div_eq_inv_mul, mul_one] using he

end Saddle.Bridge
