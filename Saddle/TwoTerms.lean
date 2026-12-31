import Saddle.RelativeSum

/-! Separated complexity for the two-term minimization used by the frozen sections. -/
noncomputable section
namespace Saddle.Oracle

open Saddle.Energy Saddle.Budgets

variable {Ω U E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {O : System Ω U} {K D : Bill} {P Q : ℝ}

theorem multiply_residual {a b d : E} {B : ℝ} (hB : 0 < B)
    (h : ‖a‖ ≤ 1/16 * ‖d‖) (e : B • a = b) : ‖b‖ ≤ B/16 * ‖d‖ := by
  rw [← e, norm_smul, Real.norm_of_nonneg hB.le]
  linarith only [mul_le_mul_of_nonneg_left h hB.le]

namespace Term

variable [CompleteSpace E] (p : Term O E P K) (q : Term O E Q D)

theorem inner_sum (B : ℝ) (hB : 0 < B) (h g : E) :
    Gets O (scale (79*H₁*weight ((1+Q)/B)) D) fun w y ↦
      ‖y + g + (q.fn w).grad y + B • (y-h)‖ ≤ B/16 * ‖y-h‖ := by
  apply (((q.ridge.divide B hB 0).relative_one (B⁻¹ • g - h)) h).post
  intro w y hv
  apply multiply_residual hB hv
  change B • (y + (B⁻¹ • g - h) + (B⁻¹ • (y + (q.fn w).grad y) + 0)) = _
  rw [add_zero, smul_add, smul_add, smul_sub, smul_inv_smul₀ hB.ne',
    smul_inv_smul₀ hB.ne', smul_sub]
  abel

theorem sum_step (B : ℝ) (hB : 0 < B) (j : ℕ) (s : E × E) :
    Gets O (K + (scale (79*H₁*weight ((1+Q)/B)) D + D)) fun w (t : E × E) ↦
      SumStep (p.fn w) (q.fn w) B (mass (j+1)) (j+1:ℝ) s.1 s.2 t.1 t.2 := by
  let i := (j+1 : ℝ)
  let A := mass (j+1)
  let h := A⁻¹ • ((A-i) • s.1 + i • s.2)
  have hA : 0 < A := by simp only [A, mass, Nat.cast_succ]; positivity
  apply Gets.bind (p.read h)
  intro g
  apply (q.inner_sum B hB h g).bind
  intro y
  apply Gets.map (q.read y) (fun d ↦ (y, s.2 - (2*B)⁻¹ • (i • (y + g + d))))
  intro w d hd hr hg
  subst d
  subst g
  refine ⟨h, y + (p.fn w).grad h + (q.fn w).grad y, ?_, rfl, hr, ?_⟩
  · exact smul_inv_smul₀ hA.ne' _
  · dsimp only
    rw [sub_sub_cancel, smul_inv_smul₀ (by positivity)]

theorem two_ordered (hpq : P ≤ Q) :
    Halves O (scale (H₂*weight P) K + scale (H₂*weight Q) D)
      fun w x ↦ x + (p.fn w).grad x + (q.fn w).grad x := by
  intro u
  let n := weight P
  let B := 64*n^2
  have hn : 1 ≤ n := weight_one p.pos
  have hB : 0 < B := by unfold B; exact mul_pos (by norm_num) (pow_pos (by linarith) _)
  let T := fun (j : ℕ) (w : Ω) (s t : E × E) ↦
    SumStep (p.fn w) (q.fn w) B (mass (j+1)) (j+1:ℝ) s.1 s.2 t.1 t.2
  have h := Gets.loop (u,u) (steps n) T (fun j _ s ↦ p.sum_step q B hB j s)
  apply Gets.weaken (b := scale (steps n) (K + (scale (79*H₁*weight ((1+Q)/B)) D + D)))
  · apply h.map Prod.fst
    rintro w t ⟨z,hz,hk,ht⟩ r hr
    have hs : r + (q.fn w).grad r = -(p.fn w).grad r := by
      apply eq_neg_of_add_eq_zero_left
      rw [add_right_comm]; exact hr
    have hc := sum_contraction (k := steps n) (p.fn w) (q.fn w) r hs
      (fun j ↦ (z j).1) (fun j ↦ (z j).2) (by simp [hz]) hB
      (by rw [p.level]; unfold B n weight
          rw [Real.sq_sqrt (by linarith [p.pos] : 0 ≤ 1+P)]; linarith)
      (Nat.le_ceil _) ht
    simpa only [hk, hz] using hc
  · intro a
    have h1 : (steps n : ℝ) ≤ H₂ * weight P := by
      apply (one_function p.pos).trans
      exact mul_le_mul_of_nonneg_right (by norm_num [H₁,H₂]) (by unfold weight; positivity)
    have h2 : (steps n : ℝ) * (79*H₁*weight ((1+Q)/B)+1) ≤ H₂ * weight Q :=
      (two_functions p.pos hpq rfl).2
    simp only [scale, Pi.add_apply]
    linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ K a from p.fee a),
      mul_le_mul_of_nonneg_right h2 (show 0 ≤ D a from q.fee a)]

theorem two :
    Halves O (scale (H₂*weight P) K + scale (H₂*weight Q) D)
      fun w x ↦ x + (p.fn w).grad x + (q.fn w).grad x := by
  rcases le_total P Q with h|h
  · exact p.two_ordered q h
  · rw [add_comm]
    apply (q.two_ordered p h).transfer
    intro w r hr
    rw [add_right_comm]; exact hr

theorem relative_two (β : E) :
    Rel O (scale (79*H₂*weight P) K + scale (79*H₂*weight Q) D)
      fun w x ↦ x + β + ((p.fn w).grad x + (q.fn w).grad x) :=
  p.relative_pair q (by norm_num [H₂]) (fun S m hm δ ↦
    (p.select S 0 m hm δ).two (q.select S 1 m hm 0)) β

end Term
end Saddle.Oracle
