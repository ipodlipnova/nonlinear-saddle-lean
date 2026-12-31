import Saddle.TraceLevels
import Saddle.TraceAdvance

noncomputable section
namespace Saddle.Oracle.Trace
open Saddle.Energy Saddle.Budgets
variable {U Ω S T V W : Type} [TopologicalSpace U] [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace V] [TopologicalSpace W]
variable {O : System Ω U} {K D R : Bill} {P Q M N c s t : ℝ} {a b : Bool} {d : ℕ}
variable {X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {G : Link O X Y M N c R} {p : S → Term O X P K} {q : S → Term O Y Q D}
variable [CompleteSpace X] [CompleteSpace Y] [Nonempty S]
namespace Linked
open Link

open Saddle.Bridge Real
variable {n B i A : ℝ}
set_option maxHeartbeats 800000 in
theorem outer_step (hG : Linked G) (hp : Reads p) (hq : Reads q) (ih : Solves O d)
    (hs : 1 ≤ s) (ht : 1 < t) (hst : s*t = c)
    (ha : Valid a P K) (hb : Valid b Q D) (hr : rank s t a b ≤ d+1)
    (hn : n = stepSize t P Q a b) (hB : B = 64*n^2)
    (hA : 0 < A) (hu : A ≤ 9 * (64*n^2)) (hi : (i/A)^2*A ≤ 2)
    {u : S → Store X Y} (hcU : Continuous u) :
    Gets O (budget (400*factor d/n) P Q (coupling s t M N) K D R)
      fun x w v ↦ G.Correct (p x) (q x) B A i w (u x) v := by
  obtain ⟨a₀⟩ := ‹Nonempty S›
  have hn1 := (step_bounds ht.le (p a₀).pos (q a₀).pos a b).1
  rw [← hn] at hn1
  have hB' : 0 < B := by rw [hB]; exact mul_pos (by norm_num) (pow_pos (by linarith) _)
  obtain ⟨hx,hy,hM,hc⟩ := metric_scales hA hn1 (p a₀).pos (q a₀).pos (G.left 0).pos G.pos hu hi hB
  obtain ⟨s',t',hl,ht',he,hls,hut,hr'⟩ :=
    inner_factors hs ht hst (p a₀).pos (q a₀).pos hn hc
  let e := remains a n P
  let f := remains b n Q
  let b₀ := fun x ↦ mix0 A i (u x).1.b
  let h := fun x ↦ mixAt A i (u x).1.y (u x).1.v
  have he' : e = false → P ≤ B/64 := by rw [hB]; exact explicit_small ha hn1
  have hf' : f = false → Q ≤ B/64 := by rw [hB]; exact explicit_small hb hn1
  have cost := allocate (p a₀).fee (q a₀).fee (G.left 0).fee (p a₀).pos (q a₀).pos (G.left 0).pos
    (G.right 0).pos ha hb hs ht.le hn hB hl ht' hls hut hx hy hM d e f
  apply Gets.weaken _ cost
  have hm : Continuous h := by unfold h mixAt mix0; fun_prop
  have hm' : Continuous b₀ := by unfold b₀ mix0; fun_prop
  apply Gets.bind ((hp.fetch (!e) (x := fun x ↦ mixAt A i (u x).1.b (u x).1.u)
    (by unfold mixAt mix0; fun_prop)).combine (hq.fetch (!f) hm) pair cp)
  let β := fun x : S × Pair X Y ↦ pair
    (shiftX A B i (u x.1).1.u (u x.1).2 x.2.fst) (shiftY B (h x.1) x.2.snd)
  have hcβ : Continuous β := by unfold β shiftX shiftY pair; fun_prop
  have hc₀ : Continuous (fun x : S × Pair X Y ↦ encode A B (u x.1).1.u (h x.1)) := by
    unfold encode; fun_prop
  have hc₁ := continuous_fst (X := S) (Y := Pair X Y)
  have sol := ((hG.pull (kx A B) (ky B) (sqrt_nonneg _) (sqrt_nonneg _)).inner
    (((hp.pre hc₁).pull (i/A * kx A B) (hm'.comp hc₁)).keep e)
    (((hq.pre hc₁).pull (ky B) (b := fun _ ↦ 0) continuous_const).keep f) ih hl ht' he
    (gate_valid e _ _) (gate_valid f _ _) (by unfold e f; omega) hcβ).start hc₀
  apply sol.bind
  have hf₂ : Continuous (fun x : (S × Pair X Y) × Pair X Y ↦ x.1.1) := by fun_prop
  exact hG.finish (hp.pre hf₂) (hq.pre hf₂) hA hB' i (hcU.comp hf₂)
    he' hf' continuous_snd continuous_fst.snd

theorem oriented (hG : Linked G) (hp : Reads p) (hq : Reads q) (ih : Solves O d)
    (hs : 1 ≤ s) (ht : 1 < t) (hst : s*t = c)
    (ha : Valid a P K) (hb : Valid b Q D) (hr : rank s t a b ≤ d+1) :
    Halves O (budget (factor (d+1)) P Q (coupling s t M N) K D R)
      (fun x ↦ G.field (p x) (q x)) := by
  obtain ⟨a₀⟩ := ‹Nonempty S›
  let n := stepSize t P Q a b
  let B := 64*n^2
  have hn : 1 ≤ n := (step_bounds ht.le (p a₀).pos (q a₀).pos a b).1
  let init : S × Pair X Y → Store X Y :=
    fun u ↦ (⟨u.2.fst,u.2.fst,u.2.snd,u.2.fst,u.2.snd⟩,0)
  have hi : Continuous init := by unfold init; fun_prop
  let : Nonempty (State X Y) := ⟨⟨0,0,0,0,0⟩⟩
  let T := fun (j : ℕ) (u : S × Pair X Y) (w : Ω) (v v' : Store X Y) ↦
    G.Correct (p u.1) (q u.1) B (mass (j+1)) (j+1:ℝ) w v v'
  have step : ∀ j < steps n, Gets O
      (budget (400*factor d/n) P Q (coupling s t M N) K D R)
      (fun x : (S × Pair X Y) × Store X Y ↦ fun w z ↦ T j x.1 w x.2 z) := by
    intro j hj
    obtain ⟨hA,_,hu,hi'⟩ := step_estimates (i := j+1) hn (by omega) hj
    rw [Nat.cast_succ] at hi'
    have hc : Continuous (fun x : (S × Pair X Y) × Store X Y ↦ x.1.1) := by fun_prop
    exact hG.outer_step (hp.pre hc) (hq.pre hc) ih hs ht hst ha hb hr rfl rfl hA hu hi'
      continuous_snd
  have h := Gets.loop hi _ T step
  have hw : 0 ≤ coupling s t M N := zero_le_one.trans (coupling_one hs ht.le)
  apply (h.weaken (total_budget (p a₀).fee (q a₀).fee (G.left 0).fee hw hn P Q d)).map
    (fun z ↦ pair z.2.1.b z.2.1.y) (by unfold pair; fun_prop)
  rintro ⟨x,u⟩ w v ⟨z,hz,hk,hz'⟩ r hroot
  let F := G.problem (p x) (q x) w r hroot
  have run : Run F B (fun j ↦ (z j).1) (steps n) := by
    intro j hj
    apply (hz' j hj).2 _ r hroot
    cases j with
    | zero => simp [mass]
    | succ j => rw [(hz' j (by omega)).1]
  have hc := contraction_at_ceil hn run (by simp [hz,init]) (by simp [hz,init])
  change √(errorSq F (z (steps n)).1) ≤ √(errorSq F (z 0).1)/2 at hc
  rw [hk,hz] at hc
  rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2 (u-r)]
  exact hc


end Linked

end Saddle.Oracle.Trace

