import Saddle.Pullback
import Saddle.Bridge

/-! Identification of the transformed field for all four explicit/implicit choices. -/
noncomputable section
namespace Saddle.Oracle

open Saddle.Energy Saddle.Budgets Saddle.Bridge Real
variable {Ω U X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {O : System Ω U} {K D R : Bill} {P Q M N c A B : ℝ}

abbrev kx (A B : ℝ) := √(A/B)
abbrev ky (B : ℝ) := √(B⁻¹)

theorem kx2 (hA : 0 < A) (hB : 0 < B) : kx A B ^ 2 = A/B := sq_sqrt (by positivity)
theorem ky2 (hB : 0 < B) : ky B ^ 2 = B⁻¹ := sq_sqrt (by positivity)
theorem kxy (hA : 0 < A) (hB : 0 < B) (c : ℝ) : kx A B * ky B * c = c*√A/B := by
  unfold kx ky
  rw [Real.sqrt_div hA.le, Real.sqrt_inv]
  field_simp
  rw [Real.sq_sqrt hB.le]
  ring

def trial (A B : ℝ) (v : Pair X Y) : Pair X Y :=
  pair (kx A B • v.fst) (ky B • v.snd)

theorem weighted {v : Pair X Y} {u r : X} {h d : Y} (hA : 0 < A) (hB : 0 < B)
    (he : ‖reply A B r ((trial A B v).fst-u) d ((trial A B v).snd-h)‖ ≤
      1/16 * ‖v-encode A B u h‖) :
    Energy.Residual B A r ((trial A B v).fst-u) d ((trial A B v).snd-h) := by
  have hd : trial A B v = decode A B v := by
    simp [trial, decode, kx, ky, pair, ← Real.sqrt_inv]
  rw [hd] at he ⊢
  have hh := center_norm hA hB (decode A B v).fst u (decode A B v).snd h
  rw [reconstruct hA hB] at hh
  rw [hh, response_norm hA hB] at he
  apply (residual_iff hA hB).mp
  linarith only [he]

def shiftX (A B i : ℝ) (u cache g : X) :=
  kx A B • ((i/A) • g - ((A-i)/A) • cache - (B/A) • u)

def shiftY (B : ℝ) (h g : Y) := ky B • (g - B • h)

theorem metric_x (hA : 0 < A) (hB : 0 < B) (i : ℝ) (v u cache g f w : X) :
    v + kx A B • w + (i/A * kx A B) • f + shiftX A B i u cache g =
    kx A B • (A⁻¹ • (A • w - (A-i) • cache + i • (g+f)) +
      (B/A) • (kx A B • v - u)) := by
  have h : kx A B • ((B/A) • (kx A B • v)) = v := by
    rw [smul_smul, smul_smul, show kx A B * (B/A) * kx A B = 1 by
      rw [mul_right_comm, ← sq, kx2 hA hB]; field_simp, one_smul]
  unfold shiftX
  rw [smul_add A⁻¹, smul_sub A⁻¹, inv_smul_smul₀ hA.ne', smul_smul A⁻¹, smul_smul A⁻¹,
    smul_sub (B/A), smul_add (kx A B) (_ - _ + _), smul_sub (kx A B) ((B/A) • _), h]
  simp only [div_eq_mul_inv]
  module

theorem metric_y (hB : 0 < B) (v h g f w : Y) :
    v + ky B • w + ky B • f + shiftY B h g =
    ky B • (w + (g+f) + B • (ky B • v - h)) := by
  have h' : ky B • (B • (ky B • v)) = v := by
    rw [smul_smul, smul_smul, show ky B * B * ky B = 1 by
      rw [mul_right_comm, ← sq, ky2 hB]; field_simp, one_smul]
  unfold shiftY
  rw [smul_sub B, smul_add (ky B) (_ + _), smul_sub (ky B) (B • _), h']
  module

namespace Link
variable (G : Link O X Y M N c R) (p : Term O X P K) (q : Term O Y Q D)

def transformed (A B i : ℝ) (e f : Bool) (b : X) :=
  (G.pull (kx A B) (ky B) (sqrt_nonneg _) (sqrt_nonneg _)).field
    ((p.pull (i/A * kx A B) b 0).keep e) ((q.pull (ky B) 0 0).keep f)

def residualX (w : Ω) (A i : ℝ) (e : Bool) (b cache g : X) (z : Pair X Y) :=
  A • (z.fst + G.dx w z.fst z.snd) - (A-i) • cache +
    i • (g + gate e ((p.fn w).grad (b + (i/A) • z.fst)))

def residualY (w : Ω) (f : Bool) (g : Y) (z : Pair X Y) :=
  z.snd + G.dy w z.fst z.snd + (g + gate f ((q.fn w).grad z.snd))

theorem identify (hA : 0 < A) (hB : 0 < B) (i : ℝ) (e f : Bool)
    (b u cache g : X) (h l : Y) (w : Ω) (v : Pair X Y) :
    let z := trial A B v
    G.transformed p q A B i e f b w v + pair (shiftX A B i u cache g) (shiftY B h l) =
    reply A B (G.residualX p w A i e b cache g z) (z.fst-u) (G.residualY q w f l z) (z.snd-h) := by
  intro z
  simp only [transformed, field, Term.keep_grad, zero_add]
  rw [G.pull_dx, G.pull_dy]
  apply same_pair
  · have he := metric_x hA hB i v.fst u cache g
      (gate e ((p.fn w).grad (b + (i/A) • z.fst))) (z.fst + G.dx w z.fst z.snd)
    nth_rw 1 [show (i/A) • z.fst = (i/A * kx A B) • v.fst from smul_smul _ _ _] at he
    exact he
  · exact metric_y hB v.snd h l (gate f ((q.fn w).grad z.snd)) (z.snd + G.dy w z.fst z.snd)

end Link
end Saddle.Oracle
