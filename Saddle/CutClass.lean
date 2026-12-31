import Saddle.CutSpace
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Topology Filter Finset Saddle.Normalization
open scoped ENNReal RealInnerProductSpace ContDiff
open Saddle.Resisting Saddle.Oracle Saddle.Simulation Saddle.Chain
variable {d m k i j : ℕ} {a b c η H A : ℝ}
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

def triple (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) : Shape :=
  ⟨1,1,3*a,3*b,3*c,one_pos,one_pos,by linarith,by linarith,by linarith⟩

/-- Turn the normalized coordinate certificate into a full oracle without moving the center. -/
theorem coordinate_class (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    {J : Pt d → ℝ} {z : Pt d} (hs : CurvatureOK (3*a) (3*b) (3*c) J)
    (hz : localSaddle J z) :
    ∃ w : Full (V d) (V d) (triple ha hb hc), w.F = payoff J ∧ SmoothPayoff w.F ∧
      StrictAt (triple ha hb hc).params w.F z := by
  let B := triple ha hb hc
  have hg : Good (B.Lx/B.μx) (B.Ly/B.μy) (B.Lxy/√(B.μx*B.μy)) (payoff J) (gx J) (gy J) := by
    simpa [B,triple] using lift_control hs (show 0 ≤ 3*c by linarith)
  let w := hg.realize (identityBases d)
  have he : w.F = payoff J := by
    funext x y
    change payoff J (√(1:ℝ) • x) (√(1:ℝ) • y) = _
    simp
  refine ⟨w,he,realize_smooth hg,?_⟩
  have he' : fromScaled B.params (rotate (identityBases d) z) = z := by
    change pair (unscale 1 z.fst) (unscale 1 z.snd) = z
    simp [unscale,pair]
    rfl
  exact he' ▸ good_saddle hg (identityBases d) z (zero_at_local (hs.sm 2) hz)

/-- Formula (9.4) for arbitrary isometries, allowing unequal target dimensions. -/
theorem arbitrary_embedding [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) {p : Pt (m+1)} {f : Pt (m+1) → ℝ}
    (hs : ∀ n, m+1 ≤ n → CurvatureOK (3*a) (3*b) (3*c)
      (localize A H η f ((1,1) : World n)))
    (hz : ∀ n, m+1 ≤ n → localSaddle (localize A H η f ((1,1) : World n))
      (plant (1,1) p))
    (U : V (m+1) →ₗᵢ[ℝ] X) (W : V (m+1) →ₗᵢ[ℝ] Y) :
    ∃ w : Full X Y (triple ha hb hc),
      w.F = localFormula (fun t ↦ cutoff A H (t^2)) (stage (cutoff η H) f m) U W ∧
      ContDiff ℝ ∞ (fun z : X × Y ↦ w.F z.1 z.2) ∧
      StrictAt (triple ha hb hc).params w.F (planted U W p) := by
  let n := max (Module.finrank ℝ X) (Module.finrank ℝ Y)
  have hd : m+1 ≤ n := (align_dim U).trans (le_max_left _ _)
  obtain ⟨I,hi,hi'⟩ := align U (show Module.finrank ℝ X ≤ n from le_max_left _ _)
  obtain ⟨J,hj,hj'⟩ := align W (show Module.finrank ℝ Y ≤ n from le_max_right _ _)
  obtain ⟨w,he,hm,hr⟩ := coordinate_class ha hb hc (hs n hd) (hz n hd)
  refine ⟨subFull w I J,?_,?_,?_⟩
  · funext x y
    change w.F (I x) (J y) = _
    rw [he]
    change ‖I x‖^2 - ‖J y‖^2 + cutoff A H (‖pair (I x) (J y)‖^2) *
      stage (cutoff η H) f m (pair (readPart m 1 (I x)) (readPart m 1 (J y))) = _
    rw [I.norm_map,J.norm_map,pair_I,hi',hj']
    rfl
  · exact hm.comp ((I.contDiff.comp contDiff_fst).prodMk (J.contDiff.comp contDiff_snd))
  · apply sub_center I J
    rw [hi,hj]
    exact hr

end Saddle.Hard.Sample
