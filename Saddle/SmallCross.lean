import Saddle.Link
import Mathlib.Tactic.Module

/-! Full adaptive contraction at mixed Lipschitz bound at most one. -/
noncomputable section
namespace Saddle.Oracle

open Saddle.Energy Saddle.Budgets

variable {Ω U X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {O : System Ω U} {K D R : Bill} {P Q M N c : ℝ}

def sliceBill (P M : ℝ) (K R : Bill) :=
  scale (79*H₂*weight (P/9)) K + scale (79*H₂*weight (M/9)) R

theorem Term.slice [CompleteSpace X] (p : Term O X P K) (q : Term O X M R) (u : X) :
    Gets O (sliceBill P M K R) fun w x ↦
      ‖x + (q.fn w).grad x + (p.fn w).grad x + (8:ℝ) • (x-u)‖ ≤ 9/16 * ‖x-u‖ := by
  apply ((p.divide 9 (by norm_num) 0).relative_two (q.divide 9 (by norm_num) 0)
    ((-(8/9):ℝ) • u) u).post
  intro w x hx
  apply multiply_residual (by norm_num : (0:ℝ)<9) hx
  simp only [divide, add_zero]
  module

def baseBill (P Q M N : ℝ) (K D R : Bill) :=
  sliceBill P M K R + (sliceBill Q N D R + (K + D + R))

theorem baseBill_le (hp : 0 ≤ P) (hq : 0 ≤ Q) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hk : 0 ≤ K) (hd : 0 ≤ D) (hr : 0 ≤ R) :
    scale (↑(12:ℕ)) (baseBill P Q M N K D R) ≤ budget H₀ P Q (coupling 1 1 M N) K D R := by
  intro a
  have hp' := corrections (weight_one hp) ((section_weights hp hp).1.trans
    (show weight P ≤ 2 * weight P by linarith [weight_one hp]))
  have hq' := corrections (weight_one hq) ((section_weights hq hq).1.trans
    (show weight Q ≤ 2 * weight Q by linarith [weight_one hq]))
  have hg := corrections (coupling_one le_rfl le_rfl) (section_weights hm hn).2
  simp only [budget, baseBill, sliceBill, scale, Pi.add_apply, Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_right hp' (show 0 ≤ K a from hk a),
    mul_le_mul_of_nonneg_right hq' (show 0 ≤ D a from hd a),
    mul_le_mul_of_nonneg_right hg (show 0 ≤ R a from hr a)]

namespace Link

variable [CompleteSpace X] [CompleteSpace Y]
    (G : Link O X Y M N c R) (p : Term O X P K) (q : Term O Y Q D)

theorem correction (b : Pair X Y) :
    Gets O (baseBill P Q M N K D R) fun w a ↦ ∀ r (hr : G.field p q w r = 0),
      ∃ v, Sections (G.problem p q w r hr) b v ∧
        a = b - (1/8:ℝ) • (G.problem p q w r hr).field v := by
  apply (p.slice (G.left b.snd) b.fst).bind
  intro x
  apply (q.slice (G.right b.fst) b.snd).bind
  intro y
  apply Gets.map (G.read_field p q (pair x y)) (fun e ↦ b - (1/8:ℝ) • e)
  intro w e he hy hx r hr
  refine ⟨pair x y, ⟨hx, ?_⟩, ?_⟩
  · change ‖y - -G.dy w b.fst y + (q.fn w).grad y + (8:ℝ) • (y-b.snd)‖ ≤ _
    rw [sub_neg_eq_add]
    exact hy
  · rw [problem_field, he]

theorem small (hc : c ≤ 1) :
    Halves O (budget H₀ P Q (coupling 1 1 M N) K D R) (G.field p q) := by
  intro u
  let T := fun (_ : ℕ) (w : Ω) (b a : Pair X Y) ↦ ∀ r (hr : G.field p q w r = 0),
    ∃ v, Sections (G.problem p q w r hr) b v ∧
      a = b - (1/8:ℝ) • (G.problem p q w r hr).field v
  have h := Gets.loop u 12 T (fun _ _ b ↦ G.correction p q b)
  apply (h.weaken (baseBill_le p.pos q.pos (G.left 0).pos (G.right 0).pos
    p.fee q.fee (G.left 0).fee)).post
  rintro w a ⟨z,hz,hk,ht⟩ r hr
  have bound := base_contraction (G.unit p q hc w r hr) z (fun j hj ↦ ht j hj r hr)
  rw [hz,hk] at bound
  exact bound

end Link
end Saddle.Oracle
