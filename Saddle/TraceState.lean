import Saddle.TraceLink
import Saddle.Uniform

noncomputable section
namespace Saddle.Oracle.Trace
open Saddle.Energy Saddle.Budgets
variable {U Ω S T V W : Type} [TopologicalSpace U] [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace V] [TopologicalSpace W]
variable {O : System Ω U} {K D R : Bill} {P Q M N c s t : ℝ} {a b : Bool} {d : ℕ}

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

scoped instance stateTopology : TopologicalSpace (State X Y) :=
  TopologicalSpace.induced (fun z ↦ (z.x,z.b,z.y,z.u,z.v)) inferInstance

theorem stateCoords : Continuous (fun z : State X Y ↦ (z.x,z.b,z.y,z.u,z.v)) :=
  continuous_induced_dom

@[fun_prop] theorem state_x : Continuous (fun z : State X Y ↦ z.x) :=
  (stateCoords (X := X) (Y := Y)).fst

@[fun_prop] theorem state_b : Continuous (fun z : State X Y ↦ z.b) :=
  (stateCoords (X := X) (Y := Y)).snd.fst

@[fun_prop] theorem state_y : Continuous (fun z : State X Y ↦ z.y) :=
  (stateCoords (X := X) (Y := Y)).snd.snd.fst

@[fun_prop] theorem state_u : Continuous (fun z : State X Y ↦ z.u) :=
  (stateCoords (X := X) (Y := Y)).snd.snd.snd.fst

@[fun_prop] theorem state_v : Continuous (fun z : State X Y ↦ z.v) :=
  (stateCoords (X := X) (Y := Y)).snd.snd.snd.snd

@[fun_prop] theorem mkState {x b u : S → X} {y v : S → Y}
    (hx : Continuous x) (hb : Continuous b) (hy : Continuous y) (hu : Continuous u)
    (hv : Continuous v) : Continuous (fun z ↦ (⟨x z,b z,y z,u z,v z⟩ : State X Y)) :=
  continuous_induced_rng.mpr (hx.prodMk (hb.prodMk (hy.prodMk (hu.prodMk hv))))
end

variable {X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {G : Link O X Y M N c R} {p : S → Term O X P K} {q : S → Term O Y Q D}

theorem Reads.pull (hp : Reads p) (k : ℝ) {b : S → X} (hb : Continuous b) :
    Reads (fun a ↦ (p a).pull k (b a) 0) := by
  constructor
  intro A _ f z hf hz
  exact (hp.get hf (z := fun a ↦ b (f a) + k • z a) (by fun_prop)).map
    (fun a ↦ k • a.2) (by fun_prop)

theorem Reads.keep (hp : Reads p) (e : Bool) : Reads (fun a ↦ (p a).keep e) := by
  constructor
  intro A _ f z hf hz
  cases e
  · exact Read.free O (v := fun _ : A ↦ (0:X)) continuous_const
  · exact hp.get hf hz

theorem Reads.fetch (hp : Reads p) (e : Bool) {x : S → X} (hx : Continuous x) :
    Read O (gate e K) fun a w ↦ gate e (((p a).fn w).grad (x a)) := by
  cases e
  · exact Read.free O (v := fun _ : S ↦ (0:X)) continuous_const
  · exact hp.get continuous_id hx

theorem Linked.pull (hG : Linked G) (k l : ℝ) (hk : 0 ≤ k) (hl : 0 ≤ l) :
    Linked (G.pull k l hk hl) := by
  constructor
  intro A _ x y hx hy
  simp only [Link.dx, Link.dy, Link.pull, Term.pull, Term.ridge, zero_add]
  exact (hG.get (x := fun a ↦ k • x a) (y := fun a ↦ l • y a)
    (by fun_prop) (by fun_prop)).map (fun a ↦ pair
      (k • (k • x a.1 + a.2.fst)) (l • (l • y a.1 + a.2.snd))) (by unfold pair; fun_prop)

omit [InnerProductSpace ℝ X] [InnerProductSpace ℝ Y] in
theorem cp : Continuous (Function.uncurry (pair (X := X) (Y := Y))) := by
  unfold Function.uncurry pair
  fun_prop

end Saddle.Oracle.Trace

