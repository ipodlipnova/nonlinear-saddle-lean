import Saddle.BoundaryClass

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

open Set
variable {B : Shape} {w v : Full (V d) (V d) (tight B)}

def gapF (w v : Full (V d) (V d) (tight B)) (x y : V d) := w.F x y - v.F x y

theorem gapX (w v : Full (V d) (V d) (tight B)) (x y a b : V d) :
    gapF w v a y - gapF w v b y = ⟪w.gx x y - v.gx x y, a-b⟫ := by
  have he (f : Full (V d) (V d) (tight B)) (u : V d) :
      f.F u y = f.F x y + ⟪f.gx x y,u-x⟫ + B.μx/2*‖u-x‖^2 :=
    le_antisymm (f.modelX y x u).2 (f.modelX y x u).1
  unfold gapF
  rw [he w a,he v a,he w b,he v b,inner_sub_left]
  simp only [inner_sub_right];ring

theorem gapY (w v : Full (V d) (V d) (tight B)) (x y a b : V d) :
    gapF w v x a - gapF w v x b = ⟪v.gy x y - w.gy x y, a-b⟫ := by
  have he (f : Full (V d) (V d) (tight B)) (u : V d) :
      -f.F x u = -f.F x y + ⟪f.gy x y,u-y⟫ + B.μy/2*‖u-y‖^2 :=
    le_antisymm (f.modelY x y u).2 (f.modelY x y u).1
  unfold gapF
  rw [inner_sub_left]
  have h := And.intro (And.intro (he w a) (he v a)) (And.intro (he w b) (he v b))
  simp only [inner_sub_right] at h ⊢
  linarith only [h]

theorem unequal_gap {r s : Pt d} (hr : StrictAt (tight B).params w.F r)
    (hs : StrictAt (tight B).params v.F s) (h : r ≠ s) :
    ∃ x y, gapF w v x y ≠ gapF w v 0 0 := by
  by_contra! hh
  apply h
  apply hs.unique.2
  intro x y
  have ha := hh r.fst r.snd
  have hb := hh x r.snd
  have hc := hh r.fst y
  unfold gapF at ha hb hc
  constructor <;> linarith only [ha,hb,hc,hr.unique.1 x y]

/-- Every pair with different saddles has a scalar affine test.
A nonzero value of this test guarantees different answers to one joint query. -/
theorem one_test {r s : Pt d} (hr : StrictAt (tight B).params w.F r)
    (hs : StrictAt (tight B).params v.F s) (h : r ≠ s) :
    ∃ (f : Pt d → ℝ), Continuous f ∧ (∃ z, f z ≠ 0) ∧
      (∀ z u t, f (z+(t:ℝ) • (u-z)) = f z+t*(f u-f z)) ∧
      (∀ z, w.reply z = v.reply z → f z = 0) := by
  obtain ⟨x,y,hxy⟩ := unequal_gap hr hs h
  by_cases hx : gapF w v x y = gapF w v 0 y
  · let a := w.gx 0 y-v.gx 0 y-(w.gx 0 0-v.gx 0 0)
    let f := fun z : Pt d ↦ gapF w v 0 y - gapF w v 0 0 + ⟪a,z.fst⟫
    have he (z : Pt d) : f z = gapF w v z.fst y - gapF w v z.fst 0 := by
      have h1 := gapX w v 0 y z.fst 0
      have h2 := gapX w v 0 0 z.fst 0
      rw [sub_zero z.fst] at h1 h2
      unfold f a;rw [inner_sub_left];linarith
    refine ⟨f,by unfold f;fun_prop,⟨0,?_⟩,?_,?_⟩
    · change _ + ⟪a,(0:V d)⟫ ≠ 0
      rw [inner_zero_right,add_zero,← hx];exact sub_ne_zero.mpr hxy
    · intro z u t
      change _ + ⟪a,z.fst+t • (u.fst-z.fst)⟫ = _
      rw [inner_add_right,real_inner_smul_right,inner_sub_right];unfold f;ring
    · intro z hz
      have hv : w.gy z.fst z.snd = v.gy z.fst z.snd := congrArg (fun t : Pt d ↦ t.snd) hz
      rw [he,gapY w v _ z.snd,hv,sub_self,inner_zero_left]
  · let a := v.gy x 0-w.gy x 0-(v.gy 0 0-w.gy 0 0)
    let f := fun z : Pt d ↦ gapF w v x 0 - gapF w v 0 0 + ⟪a,z.snd⟫
    have he (z : Pt d) : f z = gapF w v x z.snd - gapF w v 0 z.snd := by
      have h1 := gapY w v x 0 z.snd 0
      have h2 := gapY w v 0 0 z.snd 0
      rw [sub_zero z.snd] at h1 h2
      unfold f a;rw [inner_sub_left];linarith
    refine ⟨f,by unfold f;fun_prop,⟨pair x y,?_⟩,?_,?_⟩
    · rw [he];exact sub_ne_zero.mpr hx
    · intro z u t
      change _ + ⟪a,z.snd+t • (u.snd-z.snd)⟫ = _
      rw [inner_add_right,real_inner_smul_right,inner_sub_right];unfold f;ring
    · intro z hz
      have hv : w.gx z.fst z.snd = v.gx z.fst z.snd := congrArg (fun t : Pt d ↦ t.fst) hz
      rw [he,gapX w v z.fst,hv,sub_self,inner_zero_left]
end Sample
end Saddle.Hard
