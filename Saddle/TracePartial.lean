import Saddle.TraceEuclidean
noncomputable section
namespace Saddle.Oracle.Trace.Finite
open Saddle.Energy
variable {X Y S : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y] [TopologicalSpace S]
variable {Z : Type} [TopologicalSpace Z]
abbrev Vector (X Y : Type) := WithLp 2 (X × Y)

/-- Label zero requests the x component, all other labels request the y component. -/
def part (i : Oracle.Id) (z : Vector X Y) : Vector X Y :=
  if i = 0 then pair z.fst 0 else pair 0 z.snd

def partials (F : Vector X Y → Vector X Y) : Reply (Vector X Y) :=
  fun i z ↦ part i (F z)

def oneForTwo : Plan (Vector X Y) Z → Plan (Vector X Y) Z
  | .done z => .done z
  | .ask i z k => .ask 2 z (fun r ↦ oneForTwo (k (part i r)))

def twoForOne : Plan (Vector X Y) Z → Plan (Vector X Y) Z
  | .done z => .done z
  | .ask _ z k => .ask 0 z fun x ↦ .ask 1 z fun y ↦ twoForOne (k (pair x.fst y.snd))

def steps (o : Reply (Vector X Y)) : Plan (Vector X Y) Z → ℕ
  | .done _ => 0
  | .ask i z k => 1 + steps o (k (o i z))

omit [TopologicalSpace Z] in
theorem join_cost (F : Vector X Y → Vector X Y) (p : Plan (Vector X Y) Z) :
    (oneForTwo p).run (fun _ ↦ F) = p.run (partials F) ∧
    (oneForTwo p).total F = steps (partials F) p := by
  induction p with
  | done => exact ⟨rfl,rfl⟩
  | ask i z k ih =>
    have h := ih (part i (F z))
    exact ⟨h.1,congrArg (1 + ·) h.2⟩

omit [TopologicalSpace Z] in
theorem split_cost (F : Vector X Y → Vector X Y) (p : Plan (Vector X Y) Z) :
    (twoForOne p).run (partials F) = p.run (fun _ ↦ F) ∧
    steps (partials F) (twoForOne p) = 2 * p.total F := by
  induction p with
  | done => exact ⟨rfl,rfl⟩
  | ask i z k ih =>
    have h := ih (F z)
    refine ⟨h.1,?_⟩
    change 1 + (1 + steps (partials F) (twoForOne (k (F z)))) = 2 * (1 + (k (F z)).total F)
    rw [h.2]; omega

theorem join_regular {p : S → Plan (Vector X Y) Z} (h : Regular p) :
    Regular (fun s ↦ oneForTwo (p s)) := by
  induction h with
  | done f hf => exact .done _ hf
  | @ask T _ i z k hz _ ih =>
    have hc : Continuous (part (X := X) (Y := Y) i) := by
      unfold part pair
      by_cases hi : i = 0 <;> simp only [hi,if_true,if_false] <;> fun_prop
    exact .ask 2 z (fun s ↦ oneForTwo (k (s.1,part i s.2))) hz
      (ih.pre (continuous_fst.prodMk (hc.comp continuous_snd)))

theorem split_regular {p : S → Plan (Vector X Y) Z} (h : Regular p) :
    Regular (fun s ↦ twoForOne (p s)) := by
  induction h with
  | done f hf => exact .done _ hf
  | @ask T _ i z k hz _ ih =>
    let f := fun a : (T × Vector X Y) × Vector X Y ↦ (a.1.1,pair a.1.2.fst a.2.snd)
    have hc : Continuous f := by unfold f pair; fun_prop
    let j := fun s : T × Vector X Y ↦ Plan.ask 1 (z s.1)
      (fun y : Vector X Y ↦ twoForOne (k (f (s,y))))
    refine .ask 0 z j hz ?_
    exact .ask 1 (fun s : T × Vector X Y ↦ z s.1) (fun a ↦ twoForOne (k (f a)))
      (hz.comp continuous_fst) (ih.pre hc)

end Saddle.Oracle.Trace.Finite
