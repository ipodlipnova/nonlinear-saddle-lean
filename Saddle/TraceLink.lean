import Saddle.TraceSum
import Saddle.Recursive

noncomputable section
namespace Saddle.Oracle.Trace
open Saddle.Energy Saddle.Budgets
variable {U Ω S T V W : Type} [TopologicalSpace U] [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace V] [TopologicalSpace W]
variable {O : System Ω U} {K D R : Bill} {P Q M N c s t : ℝ} {a b : Bool} {d : ℕ}
variable {X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {G : Link O X Y M N c R} {p : S → Term O X P K} {q : S → Term O Y Q D}

structure Linked (G : Link O X Y M N c R) : Prop where
  get : ∀ {A : Type} [TopologicalSpace A] {x : A → X} {y : A → Y},
    Continuous x → Continuous y → Read O R (fun a w ↦ pair
      (G.dx w (x a) (y a)) (G.dy w (x a) (y a)))

namespace Linked
open Link

theorem left (hG : Linked G) {y : S → Y} (hy : Continuous y) :
    Reads (fun a ↦ G.left (y a)) := by
  constructor
  intro A _ f z hf hz
  exact (hG.get hz (hy.comp hf)).map (fun x ↦ x.2.fst) (by fun_prop)

theorem right (hG : Linked G) {x : S → X} (hx : Continuous x) :
    Reads (fun a ↦ G.right (x a)) := by
  constructor
  intro A _ f z hf hz
  exact (hG.get (hx.comp hf) hz).map (fun x ↦ x.2.snd) (by fun_prop)

theorem zero (O : System Ω U) (X Y : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] : Linked (Link.zero O X Y) :=
  ⟨fun _ _ ↦ Read.free O (v := fun _ ↦ pair (0:X) (0:Y)) continuous_const⟩

theorem swap (hG : Linked G) : Linked G.swap :=
  ⟨fun hy hx ↦ (hG.get hx hy).map (fun a ↦ pair a.2.snd a.2.fst) (by unfold pair; fun_prop)⟩

theorem divide (hG : Linked G) (m : ℝ) (hm : 0 < m) : Linked (G.divide m hm) :=
  ⟨fun hx hy ↦ (hG.get hx hy).map (fun a ↦ pair (m⁻¹ • a.2.fst + 0)
    (m⁻¹ • a.2.snd + 0)) (by unfold pair; fun_prop)⟩

theorem field (hG : Linked G) (hp : Reads p) (hq : Reads q)
    {z : S → Pair X Y} (hz : Continuous z) :
    Read O (K+D+R) fun a w ↦ G.field (p a) (q a) w (z a) := by
  have hx : Continuous (fun a ↦ (z a).fst) := by fun_prop
  have hy : Continuous (fun a ↦ (z a).snd) := by fun_prop
  exact (((hp.get continuous_id hx).combine (hq.get continuous_id hy) Prod.mk continuous_id).combine
    (hG.get hx hy) Prod.mk continuous_id).map (fun a ↦ pair
      ((z a.1).fst + a.2.2.fst + a.2.1.1) ((z a.1).snd + a.2.2.snd + a.2.1.2))
      (by unfold pair; fun_prop)

theorem reads (hG : Linked G) (hp : Reads p) (hq : Reads q) :
    Access O (fees K D R) (fun a ↦ G.components (p a) (q a)) := by
  intro i A _ _ f z hf hz
  have hx : Continuous (fun a ↦ (z a).fst) := by fun_prop
  have hy : Continuous (fun a ↦ (z a).snd) := by fun_prop
  fin_cases i
  · exact (hp.get hf hx).map (fun x ↦ pair x.2 (0:Y)) (by unfold pair; fun_prop)
  · exact (hq.get hf hy).map (fun x ↦ pair (0:X) x.2) (by unfold pair; fun_prop)
  · exact hG.get hx hy

variable [CompleteSpace X] [CompleteSpace Y] [Nonempty S]

theorem correction (hG : Linked G) (hp : Reads p) (hq : Reads q)
    {b : S → Pair X Y} (hb : Continuous b) :
    Gets O (baseBill P Q M N K D R) fun u w a ↦ ∀ r (hr : G.field (p u) (q u) w r = 0),
      ∃ v, Sections (G.problem (p u) (q u) w r hr) (b u) v ∧
        a = b u - (1/8:ℝ) • (G.problem (p u) (q u) w r hr).field v := by
  have hx : Continuous (fun a ↦ (b a).fst) := by fun_prop
  have hy : Continuous (fun a ↦ (b a).snd) := by fun_prop
  apply (hp.slice (hG.left hy) hx).bind
  apply ((hq.pre (continuous_fst (Y := X))).slice (hG.right (hx.comp continuous_fst))
    (hy.comp continuous_fst)).bind
  have hf : Continuous (fun a : (S × X) × Y ↦ a.1.1) := by fun_prop
  apply Gets.map (hG.field (hp.pre hf) (hq.pre hf) (z := fun a ↦ pair a.1.2 a.2)
    (by unfold pair; fun_prop)) (fun a ↦ b a.1.1.1 - (1/8:ℝ) • a.2) (by fun_prop)
  rintro ⟨⟨u,x⟩,y⟩ w e he hy' hx' r hr
  dsimp only [Function.comp_apply] at *
  refine ⟨pair x y, ⟨hx', ?_⟩, ?_⟩
  · change ‖y - -G.dy w (b u).fst y + ((q u).fn w).grad y + (8:ℝ) • (y-(b u).snd)‖ ≤ _
    rw [sub_neg_eq_add]
    exact hy'
  · rw [problem_field, he]

theorem small (hG : Linked G) (hp : Reads p) (hq : Reads q) (hc : c ≤ 1) :
    Halves O (budget H₀ P Q (coupling 1 1 M N) K D R)
      (fun a ↦ G.field (p a) (q a)) := by
  obtain ⟨a₀⟩ := ‹Nonempty S›
  let T := fun (_ : ℕ) (u : S × Pair X Y) (w : Ω) (b a : Pair X Y) ↦
    ∀ r (hr : G.field (p u.1) (q u.1) w r = 0),
    ∃ v, Sections (G.problem (p u.1) (q u.1) w r hr) b v ∧
      a = b - (1/8:ℝ) • (G.problem (p u.1) (q u.1) w r hr).field v
  have hf : Continuous (fun a : (S × Pair X Y) × Pair X Y ↦ a.1.1) := by fun_prop
  have h := Gets.loop continuous_snd 12 T (fun _ _ ↦
    hG.correction (hp.pre hf) (hq.pre hf) continuous_snd)
  apply (h.weaken (baseBill_le (p a₀).pos (q a₀).pos (G.left 0).pos (G.right 0).pos
    (p a₀).fee (q a₀).fee (G.left 0).fee)).post
  rintro ⟨s,u⟩ w a ⟨z,hz,hk,ht⟩ r hr
  have bound := base_contraction (G.unit (p s) (q s) hc w r hr) z (fun j hj ↦ ht j hj r hr)
  rw [hz,hk] at bound
  exact bound
end Linked

end Saddle.Oracle.Trace

