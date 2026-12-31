import Saddle.TraceState

noncomputable section
namespace Saddle.Oracle.Trace
open Saddle.Energy Saddle.Budgets
variable {U Ω S T V W : Type} [TopologicalSpace U] [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace V] [TopologicalSpace W]
variable {O : System Ω U} {K D R : Bill} {P Q M N c s t : ℝ} {a b : Bool} {d : ℕ}
variable {X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {G : Link O X Y M N c R} {p : S → Term O X P K} {q : S → Term O Y Q D}

open Saddle.Bridge Link
variable {A B : ℝ} {e f : Bool}

theorem Linked.finish (hG : Linked G) (hp : Reads p) (hq : Reads q) (hA : 0 < A) (hB : 0 < B) (i : ℝ)
    {s : S → Store X Y} (hs : Continuous s)
    (he : e = false → P ≤ B/64) (hf : f = false → Q ≤ B/64)
    {v r : S → Pair X Y} (hv : Continuous v) (hr : Continuous r) :
    let h := fun a ↦ mixAt A i (s a).1.y (s a).1.v
    Gets O (post e f K D R) fun a w t ↦
      ‖G.transformed (p a) (q a) A B i e f (mix0 A i (s a).1.b) w (v a) +
        pair (shiftX A B i (s a).1.u (s a).2 (r a).fst) (shiftY B (h a) (r a).snd)‖ ≤
          1/16 * ‖v a-encode A B (s a).1.u (h a)‖ →
      r a = pair (gate (!e) (((p a).fn w).grad (mixAt A i (s a).1.b (s a).1.u)))
        (gate (!f) (((q a).fn w).grad (h a))) →
      G.Correct (p a) (q a) B A i w (s a) t := by
  intro h
  let z := fun a ↦ trial A B (v a)
  have hz : Continuous z := by unfold z trial pair; fun_prop
  have hx : Continuous (fun a ↦ (z a).fst) := by fun_prop
  have hy : Continuous (fun a ↦ (z a).snd) := by fun_prop
  have ha := ((hp.fetch e (x := fun a ↦ mixAt A i (s a).1.b (z a).fst)
    (by unfold mixAt mix0; fun_prop)).combine (hq.fetch f hy) pair cp).combine
    (hG.get hx hy) Prod.mk continuous_id
  apply Gets.map ha (fun out ↦
    let a := out.1
    let cache := (z a).fst + out.2.2.fst
    let d := A • cache - (A-i) • (s a).2 + i • ((r a).fst + out.2.1.fst)
    let l := (z a).snd + out.2.2.snd + ((r a).snd + out.2.1.snd)
    advance B A i (s a) (z a) cache d l)
    (by unfold advance mixAt mix0; fun_prop)
  intro a w out hout hv' hg
  subst out
  rw [identify G (p a) (q a) hA hB] at hv'
  exact G.advance_ok (p a) (q a) hA hB i (s a) he hf w (z a) (r a).fst (r a).snd
    (congrArg (fun z : Pair X Y ↦ z.fst) hg) (congrArg (fun z : Pair X Y ↦ z.snd) hg)
    (weighted hA hB hv')

end Saddle.Oracle.Trace

