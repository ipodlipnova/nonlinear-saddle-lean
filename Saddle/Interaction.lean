import Saddle.RandomPrefix
import Saddle.Stopping

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}


abbrev ReplyFn (d : ℕ) := World d → Point (V d) → ℝ × Point (V d)

def run (resp : ℕ → ReplyFn d) (ask : History (V d) → Point (V d))
    (u : World d) : ℕ → History (V d)
  | 0 => []
  | t+1 =>
    let l := run resp ask u t
    let z := ask l
    (z,resp t u z) :: l

/-- Only a local statement about answers at a single point is required.
No agreement of trajectories is assumed. -/
structure SimulationData (d m T : ℕ) (η R₀ : ℝ) where
  actual : ReplyFn d
  virtual : ℕ → ReplyFn d
  determined : ∀ k, k < T → ∀ u v, same (k+1) u v → ∀ z, virtual k u z = virtual k v z
  exact_reply : ∀ k, k < T → ∀ u z, hidden m k u (guard R₀ z) < η^2 →
    virtual k u z = actual u z

variable (D : SimulationData d m T η R₀) (ask out : History (V d) → Point (V d))

theorem SimulationData.known (hk : k ≤ T) : Known k (fun u ↦ run D.virtual ask u k) := by
  induction k with
  | zero => intro u v _;rfl
  | succ k ih =>
    intro u v h
    have he := ih (by omega) u v (fun i hi ↦ h i (by omega))
    simp only [run] at *
    rw [he,D.determined k hk u v h]

def SimulationData.trial (i : Fin T) (u : World d) :=
  guard R₀ (ask (run D.virtual ask u i.val))

def SimulationData.answer (u : World d) := out (run D.virtual ask u T)

theorem SimulationData.identical (u : World d)
    (hs : ∀ i : Fin T, hidden m i.val u (D.trial ask i u) < η^2) :
    run D.virtual ask u T = run (fun _ ↦ D.actual) ask u T := by
  suffices ∀ k ≤ T, run D.virtual ask u k = run (fun _ ↦ D.actual) ask u k from this T le_rfl
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run,run,← ih (by omega)]
    exact congrArg (fun r ↦ (ask (run D.virtual ask u k),r) :: run D.virtual ask u k)
      (D.exact_reply k hk _ _ (hs ⟨k,hk⟩))

def errorOf (T : ℕ) (resp : ReplyFn d) (p : World d → Point (V d))
    (ask out : History (V d) → Point (V d)) (u : World d) :=
  ‖out (run (fun _ ↦ resp) ask u T) - p u‖

structure Target (m T : ℕ) (R ε : ℝ) (p : World d → Point (V d)) : Prop where
  radius : ∀ u, ‖p u‖ = R
  tail : ∀ u, 2*ε^2*R^2 < hidden m T u (p u)

variable {p : World d → Point (V d)}
theorem SimulationData.failure (hp : Target m T R ε p)
    (hT : T ≤ m+1) (hm : m+1 ≤ d) (hd : T < d) (hη : 0 < η) (h₀ : 0 ≤ R₀)
    (he : 0 < ε) (hu : ε ≤ 1/2) (hr : 0 < R)
    (risk_ok : risk m d T R₀ η (ε/2) ≤ 1/100) :
    99/100 ≤ (law d).real {u | 11/10*(ε*R) < errorOf T D.actual p ask out u} := by
  let Q := fun i : Fin T ↦ fun u ↦ hidden m i.val u (D.trial ask i u)
  let Y := fun u ↦ hidden m T u (guard (2*R) (D.answer ask out u))
  have hQ (i : Fin T) : SampleBound (law d) m d i.val R₀ (Q i) := by
    refine sample (x:=D.trial ask i) ?_ (fun _ ↦ guard_bound h₀ _) (by omega) hm (by omega)
    intro u v hs
    unfold trial
    exact congrArg (fun l ↦ guard R₀ (ask l)) (D.known ask i.isLt.le u v hs)
  have hY : SampleBound (law d) m d T (2*R) Y := by
    refine sample (x:=fun u ↦ guard (2*R) (D.answer ask out u)) ?_
      (fun _ ↦ guard_bound (by positivity) _) hT hm hd
    intro u v hs
    unfold answer
    exact congrArg (fun l ↦ guard (2*R) (out l)) (D.known ask le_rfl u v hs)
  have hb := (union_bound hT hd hη (half_pos he) (by positivity) hQ hY).trans risk_ok
  have ha : Set.univ ⊆ bad Q Y η (ε/2) (2*R) ∪
      {u | 11/10*(ε*R) < errorOf T D.actual p ask out u} := by
    intro u _
    apply or_iff_not_imp_left.mpr
    intro hn
    have hs : ∀ i : Fin T, Q i u < η^2 := fun i ↦
      lt_of_not_ge (fun h ↦ hn (Or.inl (Set.mem_iUnion.mpr ⟨i,h⟩)))
    have hy : Y u < (ε/2*(2*R)/4)^2 := lt_of_not_ge fun h ↦ hn (Or.inr h)
    change 11/10*(ε*R) < errorOf _ _ _ _ _ _
    unfold errorOf
    rw [← D.identical ask u hs]
    exact miss he hu (hp.radius u) (hp.tail u) hy
  have hw := (measureReal_mono (μ:=law d) ha).trans (measureReal_union_le _ _)
  rw [probReal_univ] at hw
  linarith only [hw,hb]
end Sample
end Saddle.Hard
