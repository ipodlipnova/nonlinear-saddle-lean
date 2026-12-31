import Saddle.Update

/-! The large-cross case with a fixed orientation. Every actual step obeys the
same allowance. The previous coupling reply is cached in the state. -/
noncomputable section
namespace Saddle.Oracle

open Saddle.Energy Saddle.Budgets Saddle.Bridge Real
variable {Ω U X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable {O : System Ω U} {K D R : Bill} {P Q M N c A B n i s t : ℝ} {a b : Bool} {d : ℕ}

namespace Link
variable (G : Link O X Y M N c R) (p : Term O X P K) (q : Term O Y Q D)

theorem outer_step (ih : Solves O d) (hs : 1 ≤ s) (ht : 1 < t) (hst : s*t = c)
    (ha : Valid a P K) (hb : Valid b Q D) (hr : rank s t a b ≤ d+1)
    (hn : n = stepSize t P Q a b) (hB : B = 64*n^2)
    (hA : 0 < A) (hu : A ≤ 9 * (64*n^2)) (hi : (i/A)^2*A ≤ 2) (u : Store X Y) :
    Gets O (budget (400*factor d/n) P Q (coupling s t M N) K D R)
      fun w v ↦ G.Correct p q B A i w u v := by
  have hn1 := (step_bounds ht.le p.pos q.pos a b).1
  rw [← hn] at hn1
  have hB' : 0 < B := by rw [hB]; exact mul_pos (by norm_num) (pow_pos (by linarith) _)
  obtain ⟨hx,hy,hM,hc⟩ := metric_scales hA hn1 p.pos q.pos (G.left 0).pos G.pos hu hi hB
  obtain ⟨s',t',hl,ht',he,hls,hut,hr'⟩ :=
    inner_factors hs ht hst p.pos q.pos hn hc
  let e := remains a n P
  let f := remains b n Q
  let b₀ := mix0 A i u.1.b
  let h := mixAt A i u.1.y u.1.v
  have he' : e = false → P ≤ B/64 := by rw [hB]; exact explicit_small ha hn1
  have hf' : f = false → Q ≤ B/64 := by rw [hB]; exact explicit_small hb hn1
  have cost := allocate p.fee q.fee (G.left 0).fee p.pos q.pos (G.left 0).pos
    (G.right 0).pos ha hb hs ht.le hn hB hl ht' hls hut hx hy hM d e f
  apply Gets.weaken _ cost
  apply Gets.bind ((p.fetch (!e) (mixAt A i u.1.b u.1.u)).combine (q.fetch (!f) h) pair)
  intro x
  let β := pair (shiftX A B i u.1.u u.2 x.fst) (shiftY B h x.snd)
  have sol := (G.pull (kx A B) (ky B) (sqrt_nonneg _) (sqrt_nonneg _)).inner
    ((p.pull (i/A * kx A B) b₀ 0).keep e) ((q.pull (ky B) 0 0).keep f) ih hl ht' he
    (gate_valid e _ _) (gate_valid f _ _) (by unfold e f; omega) β (encode A B u.1.u h)
  apply sol.bind
  intro v
  exact G.finish_step p q hA hB' i u he' hf' v x.fst x.snd

theorem oriented (ih : Solves O d) (hs : 1 ≤ s) (ht : 1 < t) (hst : s*t = c)
    (ha : Valid a P K) (hb : Valid b Q D) (hr : rank s t a b ≤ d+1) :
    Halves O (budget (factor (d+1)) P Q (coupling s t M N) K D R) (G.field p q) := by
  intro u
  let n := stepSize t P Q a b
  let B := 64*n^2
  have hn : 1 ≤ n := (step_bounds ht.le p.pos q.pos a b).1
  let init : Store X Y := (⟨u.fst,u.fst,u.snd,u.fst,u.snd⟩,0)
  let T := fun (j : ℕ) (w : Ω) (v v' : Store X Y) ↦
    G.Correct p q B (mass (j+1)) (j+1:ℝ) w v v'
  have step : ∀ j < steps n, ∀ v, Gets O
      (budget (400*factor d/n) P Q (coupling s t M N) K D R)
      (fun w z ↦ T j w v z) := by
    intro j hj v
    obtain ⟨hA,_,hu,hi⟩ := step_estimates (i := j+1) hn (by omega) hj
    rw [Nat.cast_succ] at hi
    exact G.outer_step p q ih hs ht hst ha hb hr rfl rfl hA hu hi v
  have h := Gets.loop init _ T step
  have hw : 0 ≤ coupling s t M N := zero_le_one.trans (coupling_one hs ht.le)
  apply (h.weaken (total_budget p.fee q.fee (G.left 0).fee hw hn P Q d)).map
    (fun z ↦ pair z.1.b z.1.y)
  rintro w v ⟨z,hz,hk,hz'⟩ r hroot
  let F := G.problem p q w r hroot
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

end Link
end Saddle.Oracle
