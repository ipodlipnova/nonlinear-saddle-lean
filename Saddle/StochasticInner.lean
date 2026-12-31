import Saddle.StochasticCost
import Saddle.Batched

/-! # The uniform coupling-only program for Algorithm 4 -/
noncomputable section
namespace Saddle.Stochastic
open Real Budgets Oracle Oracle.Trace Bridge Energy
open scoped Saddle.Oracle.Trace

variable {W U X Y : Type} [TopologicalSpace U]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {O : System W U} {R : Bill} {M N c n A : ℝ} {G : Link O X Y M N c R}

theorem continuous_execution {S V : Type} [TopologicalSpace S] [TopologicalSpace V]
    {p : S → Plan U V} (hp : Regular p) {o : Reply U} (h : ∀ i, Continuous (o i)) :
    Continuous (fun s ↦ (p s).run o) := by
  induction hp with
  | done _ hf => exact hf
  | ask i _ _ hx _ ih => exact ih.comp (continuous_id.prodMk ((h i).comp hx))

def fee (M N c n : ℝ) :=
  237 * factor 4 * (4*n*√(1+M) + 2*target M N c) / n

theorem solve_shift (hG : Linked G) (hm : M ≤ N) (hn : 1 ≤ n) (ha : 0 < A)
    (hu : A ≤ 9 * (64 * n ^ 2)) :
    let B := 64*n^2
    let L := G.pull (kx A B) (ky B) (sqrt_nonneg _) (sqrt_nonneg _)
    Rel O (scale (fee M N c n) R) (fun b : Pair X Y ↦ fun w z ↦
      L.field (Term.zero O X) (Term.zero O Y) w z + b) := by
  intro B L
  obtain ⟨hs,ht,hst,hw⟩ := optimize (L.left 0).pos (L.right 0).pos L.pos
  have hh : Linked L := hG.pull _ _ _ _
  have ok : Valid false 0 0 := fun _ ↦ ⟨rfl,rfl⟩
  have sol := hh.inner (Reads.zero O X) (Reads.zero O Y) (Trace.solve_all O 4)
    hs ht hst ok ok (rank_le_four _ _ _ _) (continuous_id (X := Pair X Y))
  apply Trace.Gets.weaken sol
  intro j
  simp only [budget, scale, Pi.add_apply, Pi.zero_apply, mul_zero, zero_add]
  apply mul_le_mul_of_nonneg_right _ ((G.left 0).fee j)
  have hc := factor_one 4
  have ht' := metric_target (G.left 0).pos hm G.pos hn ha hu
  have ht'' := (le_div_iff₀' (by linarith : 0 < n)).mpr ht'
  unfold fee
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left hw
    (by linarith : 0 ≤ 79 * factor 4)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left ht'' (show 0 ≤ factor 4 by linarith)]


abbrev Input (X Y : Type) := State X Y × X × Y

def Ready (G : Link O X Y M N c R) (w : W) (B : ℝ) (F : Noisy.Problem X Y) :=
  F.p.L ≤ B/64 ∧ F.q.L ≤ B/64 ∧
  (∀ x y, F.w x y = x + G.dx w x y) ∧ (∀ x y, F.e x y = y + G.dy w x y)

def Correct (G : Link O X Y M N c R) (B : ℝ) (j : ℕ)
    (u : Input X Y) (w : W) (v : State X Y) :=
  ∀ F, Ready G w B F → ∀ (a : X) (b : Y),
    u.2.1 = F.p.grad (Noisy.xQuery j u.1) + a →
    u.2.2 = F.q.grad (Noisy.yQuery j u.1) + b →
    ∃ r d, Noisy.Step F B (mass (j+1)) (j+1 : ℝ) u.1 v
      (Noisy.yQuery j u.1) (Noisy.xQuery j u.1) r d a b

set_option maxHeartbeats 1500000 in
/-- Each execution takes sampled vectors as arguments and calls only the coupling.
We charge an extra evaluation of the previous coupling even when it can be cached. -/
theorem one_step (hG : Linked G) (hm : M ≤ N) (hn : 1 ≤ n) {j : ℕ} (hj : j < steps n) :
    Trace.Gets O (scale (allowance M N c n) R) (Correct G (64*n^2) j) := by
  let B := 64*n^2
  let A := mass (j+1)
  let i := (j+1:ℝ)
  have hB : 0 < B := by
    unfold B
    have : 0 < n := by linarith
    positivity
  obtain ⟨ha,_,hu,_⟩ := step_estimates (i := j+1) hn (by omega) hj
  have hA : 0 < A := ha
  have he : scale (allowance M N c n) R = R + (scale (fee M N c n) R + R) := by
    ext; simp [scale, allowance, fee]; ring
  rw [he]
  apply Trace.Gets.bind (hG.get (x := fun u : Input X Y ↦ u.1.x)
    (y := fun u ↦ u.1.y) (by fun_prop) (by fun_prop))
  let beta := fun t : Input X Y × Pair X Y ↦ pair
    (shiftX A B i t.1.1.u (t.1.1.x + t.2.fst) t.1.2.1)
    (shiftY B (Noisy.yQuery j t.1.1) t.1.2.2)
  let start := fun t : Input X Y × Pair X Y ↦ encode A B t.1.1.u (Noisy.yQuery j t.1.1)
  have hb : Continuous beta := by
    unfold beta shiftX shiftY pair Noisy.yQuery mixAt mix0; fun_prop
  have hs : Continuous start := by unfold start encode Noisy.yQuery mixAt mix0; fun_prop
  apply Trace.Gets.bind (Trace.Gets.pre (solve_shift hG hm hn hA hu) (hb.prodMk hs))
  let z := fun t : (Input X Y × Pair X Y) × Pair X Y ↦ trial A B t.2
  apply Trace.Gets.map (hG.get (x := fun t ↦ (z t).fst) (y := fun t ↦ (z t).snd)
    (by unfold z trial pair; fun_prop) (by unfold z trial pair; fun_prop)) (fun v ↦
      let u := v.1.1.1
      let t := z v.1
      let prev := u.1.x + v.1.1.2.fst
      let cur := t.fst + v.2.fst
      let r := A • cur - (A-i) • prev + i • u.2.1
      let d := t.snd + v.2.snd + u.2.2
      (advance B A i (u.1,prev) t cur r d).1)
    (by unfold advance z trial pair mixAt mix0; fun_prop)
  rintro ⟨⟨u,l⟩,v⟩ w ans hans hv hl F ⟨hp,hq,hw,hd⟩ a b hp' hq'
  subst ans
  dsimp only at hl hp' hq'
  subst l
  let h := Noisy.yQuery j u.1
  let t := trial A B v
  let prev := u.1.x + G.dx w u.1.x u.1.y
  let r := A • (t.fst + G.dx w t.fst t.snd) - (A-i) • prev + i • u.2.1
  let d := t.snd + G.dy w t.fst t.snd + u.2.2
  have hid := Link.identify G (Term.zero O X) (Term.zero O Y) hA hB i false false
    0 u.1.u prev u.2.1 h u.2.2 w v
  simp only [Link.residualX, Link.residualY, gate, Bool.false_eq_true, if_false, add_zero] at hid
  have hres : ‖reply A B r (t.fst-u.1.u) d (t.snd-h)‖ ≤ 1/16 * ‖v-encode A B u.1.u h‖ := by
    unfold r d t
    rw [← hid]
    exact hv
  refine ⟨r,d,mixAt_ok hA i _ _,mixAt_ok hA i _ _,mixAt_ok hA i _ _,hp,hq,?_,?_,?_,?_,
    weighted hA hB hres⟩
  · rw [hw,hw,← hp']; rfl
  · rw [hd,add_assoc _ (F.q.grad _) b,← hq']; rfl
  · change B • (u.1.u - (u.1.u - B⁻¹ • r)) = r; simp only [sub_sub_cancel, smul_inv_smul₀ hB.ne']
  · change (2 * B) • (u.1.v - (u.1.v - (2*B)⁻¹ • (i • d))) = i • d; simp only [sub_sub_cancel, smul_inv_smul₀ (show 2*B ≠ 0 by positivity)]


abbrev Program (U X Y : Type) := ℕ → Input X Y → Plan U (State X Y)

def applyStep (P : Program U X Y) (o : Reply U) (j : ℕ) : Noisy.StepMap X Y :=
  fun x ↦ (P j x).run o

structure Solver (G : Link O X Y M N c R) (n : ℝ) (P : Program U X Y) : Prop where
  regular : ∀ j < steps n, Regular (P j)
  output : ∀ j < steps n, ∀ u w, Correct G (64*n^2) j u w (applyStep P (O w) j u)
  calls : ∀ j < steps n, ∀ u w i, ((P j u).count (O w) i : ℝ) ≤ allowance M N c n * R i

theorem solver (hG : Linked G) (hm : M ≤ N) (hn : 1 ≤ n) :
    ∃ P, Solver G n P := by
  have ht (j : ℕ) : ∃ t : Input X Y → Plan U (State X Y), j < steps n →
      Regular t ∧ ∀ u w, Correct G (64*n^2) j u w ((t u).run (O w)) ∧
        ∀ i, ((t u).count (O w) i : ℝ) ≤ allowance M N c n * R i := by
    by_cases hj : j < steps n
    · obtain ⟨t,ht⟩ := one_step hG hm hn hj
      exact ⟨t,fun _ ↦ ht⟩
    exact ⟨fun u ↦ .done u.1,fun h ↦ False.elim (hj h)⟩
  choose t h using ht
  exact ⟨t,fun j hj ↦ (h j hj).1,fun j hj u w ↦ ((h j hj).2 u w).1,
    fun j hj u w ↦ ((h j hj).2 u w).2⟩

omit [CompleteSpace X] [CompleteSpace Y] in
theorem Solver.correct {P : Program U X Y} {w : W} {F : Noisy.Problem X Y}
    (h : Solver G n P) (hO : ∀ i, Continuous (O w i)) (hf : Ready G w (64*n^2) F) :
    ∀ j < steps n, Continuous (applyStep P (O w) j) ∧
      Noisy.IsStep F (64*n^2) j (applyStep P (O w) j) := by
  intro j hj
  refine ⟨continuous_execution (h.regular j hj) hO, ?_⟩
  intro s a b ξ h'
  exact h.output j hj (s,F.p.grad ξ + a,F.q.grad h' + b) w F hf a b rfl rfl

end Saddle.Stochastic
