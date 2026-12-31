import Saddle.PaperSupport
noncomputable section
namespace Saddle.Hard.LocalBlock
open Real Filter Finset Saddle.Chain Saddle.Curvature Saddle.Resisting Saddle.Oracle
open scoped Topology RealInnerProductSpace ContDiff

variable {r : ℕ} {C : ℝ}

theorem field_smooth (M : ℝ) :
    ContDiff ℝ ∞ (fun z : Space r × Space r ↦ field M z.1 z.2) := by
  let f := fun (z : Space r × Space r) a ↦ G M a z.2
  have he : ContDiff ℝ ∞ (Function.uncurry f) :=
    by
      change ContDiff ℝ ∞ ((fun z : Space r × Space r ↦ G M z.1 z.2) ∘
        (fun z : (Space r × Space r) × Space r ↦ (z.2,z.1.2)))
      exact (smooth M).comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  have hd := he.fderiv (g := fun z ↦ z.1) (n := ∞) contDiff_fst (by simp)
  exact (InnerProductSpace.toDual ℝ (Space r)).symm.toContinuousLinearEquiv.contDiff.comp hd

/-- Lemma 6.2 in the Euclidean norm. Fields are the gradients of the two signed
sections. The final equation identifies every directional derivative of U on the ray. -/
theorem paper_local (hc : Bounds C) (hr : 2 ≤ r) :
    let M := 100*C
    let L := 14352*M*r^2
    ContDiff ℝ ∞ (fun z : Space r × Space r ↦ G M z.1 z.2) ∧
    ContDiff ℝ ∞ (fun z : Space r × Space r ↦ field M z.1 z.2) ∧
    (∀ y : Space r, ConvexOn ℝ Set.univ (fun x ↦ G M x y)) ∧
    (∀ x : Space r, ConcaveOn ℝ Set.univ (fun y ↦ G M x y)) ∧
    (∀ x y : Space r,
      HasGradientAt (fun z ↦ G M z y) (field M x y) x ∧
      HasGradientAt (fun z ↦ -G M x z) (field M y x) y ∧
      ‖fderiv ℝ (fun z ↦ field M z y) x‖ ≤ L ∧
      ‖fderiv ℝ (fun z ↦ field M z x) y‖ ≤ L ∧
      ‖fderiv ℝ (fun z ↦ field M x z) y‖ ≤ C ∧
      ‖fderiv ℝ (fun z ↦ field M y z) x‖ ≤ C) ∧
    field M (0 : Space r) 0 = 0 ∧
    (∀ (k : ℕ) (x y : Space r), x ∈ coordPrefix (r+1) k → y ∈ coordPrefix (r+1) k →
      field M x y ∈ coordPrefix (r+1) (k+1) ∧ field M y x ∈ coordPrefix (r+1) (k+1)) ∧
    (∀ A : ℝ, 4 ≤ A → 0 ≤ leftSlope A ∧ leftSlope A ≤ 7 ∧ 0 ≤ slope A ∧ slope A ≤ 5 ∧
      ∀ z : Space r, ⟪gradient potential (ray r A),z⟫ =
        leftSlope A * pad z 0 + slope A * pad z r) := by
  intro M L
  have hC := zero_le_one.trans hc.one
  have hL : 0 ≤ L := by unfold L M; positivity
  have hv (y : Space r) : ConvexOn ℝ Set.univ (fun x ↦ G M x y) :=
    strongConvexOn_zero.mp (models_strong (models hc hr y))
  have hs (x : Space r) : (fun y ↦ -G M x y) = (fun y ↦ G M y x) := by
    funext y
    exact (block_skew M r (pad y) (pad x)).symm
  refine ⟨smooth _,field_smooth _,hv,?_,?_,origin _,
    fun _ x y hx hy ↦ ⟨support _ x y hx hy,support _ y x hy hx⟩,?_⟩
  · intro x
    have hh := hv x
    rw [← hs] at hh
    have hneg : ConcaveOn ℝ Set.univ (fun y ↦ - -G M x y) := hh.neg
    simp only [neg_neg] at hneg
    exact hneg
  · intro x y
    refine ⟨field_at _ _ _,?_,op_bound hL (models_lip (models hc hr y) le_rfl hL) x,
      op_bound hL (models_lip (models hc hr x) le_rfl hL) y,
      op_bound hC (cross hc hr x) y,op_bound hC (cross hc hr y) x⟩
    rw [hs]
    exact field_at _ _ _
  · intro A ha
    exact ⟨(left_range ha).1,(left_range ha).2,(slope_bound ha).1,(slope_bound ha).2,slopes hr A⟩

end Saddle.Hard.LocalBlock
