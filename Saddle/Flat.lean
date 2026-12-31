import Saddle.Block

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

def leftSlope (A : ℝ) :=
  (√(1+A^2)-A)*(A/√(1+A^2)-1) + 1 + slope A

theorem left_range {A : ℝ} (ha : 4 ≤ A) : 0 ≤ leftSlope A ∧ leftSlope A ≤ 7 := by
  let d := √(1+A^2)
  have he : d^2 = 1+A^2 := sq_sqrt (by positivity)
  have hd : 0 < d := by unfold d; positivity
  have ha' : A ≤ d := le_of_sq_le_sq (by linarith) hd.le
  have hb : d ≤ A+1 := le_of_sq_le_sq (by linarith) (by linarith)
  have hc : 0 ≤ A/d := div_nonneg (by linarith) hd.le
  have hu : A/d ≤ 1 := (div_le_one hd).mpr ha'
  have hg := mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hu)
  have hf := mul_le_one₀ (show d-A ≤ 1 by linarith) (sub_nonneg.mpr hu) (by linarith)
  change 0 ≤ (d-A)*(A/d-1)+1+slope A ∧ (d-A)*(A/d-1)+1+slope A ≤ 7
  constructor <;> linarith [slope_bound ha]

theorem phi1_flat {a b : ℝ} (ha : 4 ≤ a) (hb : 4 ≤ b) (i j : ℝ) :
    phi1 (a,b,a,b) (i,0,j,0) = b*(i-j) := by
  have hf : ContinuousAt (fun t : ℝ ↦ (a+t*i,b,a+t*j,b)) 0 := by fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝 0, coupling (a+t*i) b (a+t*j) b = (a+t*i)*b-(a+t*j)*b :=
    hf.tendsto.eventually (by simpa using coupling_near_diagonal ha hb)
  have h := (phi_jet a b a b i j).first.unique
    (((Jet.affine a i).first.mul_const b).sub ((Jet.affine a j).first.mul_const b)
      |>.congr_of_eventuallyEq he)
  exact h.trans (by ring)

theorem dot_zero {r : ℕ} {x : Seq} (hf : ∀ i < r, diff r x i = 0) (h : Seq) :
    dotD r x h = 0 :=
  sum_eq_zero fun i hi ↦ by rw [hf i (mem_range.mp hi),zero_mul]

theorem B1_flat {r : ℕ} {a b : ℝ} (ha : 4 ≤ a) (hb : 4 ≤ b)
    {x y : Seq} (hx : x 0 = a) (hx' : x r = a) (hy : y 0 = b) (hy' : y r = b)
    (hf : ∀ i < r, diff r x i = 0) (M : ℝ) (h : Seq) :
    B1 M r x y h =
      M*(leftSlope a * h 0 + slope a * h r) + b*(h 0-h r) := by
  have he : diffEnergy r x = 0 := sum_eq_zero fun i hi ↦ by simp [hf i (mem_range.mp hi)]
  simp only [B1,U1,dot_zero hf,gap1,gap,rad1,radius,hx,hx',he,endpoint,hy,hy',dir,
    phi1_flat ha hb,leftSlope,add_zero]
  ring

theorem phi1_zero (i j : ℝ) : phi1 (0,0,0,0) (i,0,j,0) = 0 := by
  have hf : ContinuousAt (fun t : ℝ ↦ (0+t*i,0,0+t*j,(0:ℝ)) : ℝ → Quad) 0 := by fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝 0, coupling (0+t*i) 0 (0+t*j) 0 = 0 :=
    hf.tendsto.eventually (by simpa using coupling_near_origin)
  exact (phi_jet 0 0 0 0 i j).first.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)

theorem phi1_hidden (a b j : ℝ) : phi1 (a,b,0,0) (0,0,j,0) = 0 := by
  have hd : HasDerivAt (fun u ↦ coupling a b u 0) 0 (0*j) := by simpa using coupling_dx a b
  have h := hd.comp 0 ((hasDerivAt_id' 0).mul_const j)
  simpa [Function.comp_def] using
    (phi_jet a b 0 0 0 j).first.unique (by simpa [Function.comp_def] using h :
      HasDerivAt (fun t : ℝ ↦ coupling (a+t*0) b (0+t*j) 0) 0 0)

def SpanOK (r : ℕ) (x y h : Seq) : Prop :=
  (∀ i < r, diff r x i * diff r h i = 0) ∧
   ((h 0 = 0 ∧ (h r = 0 ∨ (x r = 0 ∧ y r = 0))) ∨
    (x 0 = 0 ∧ y 0 = 0 ∧ x r = 0 ∧ y r = 0 ∧ ∀ i < r, diff r x i = 0))

theorem B1_hidden {r : ℕ} {x y h : Seq} (hs : SpanOK r x y h) (M : ℝ) :
    B1 M r x y h = 0 := by
  have hd : dotD r x h = 0 := sum_eq_zero fun i hi ↦ hs.1 i (mem_range.mp hi)
  rcases hs.2 with ⟨hl,hu|⟨hx,hy⟩⟩|⟨hx,hy,hx',hy',hf⟩
  · have hh : dir r h = 0 := by simp [dir,hl,hu]
    simp [B1,U1,gap1,rad1,hd,hl,hu,hh,phi1]
  · simp [B1,U1,gap1,rad1,hd,hl,hx,hy,dir,endpoint,phi1_hidden]
  · have he : diffEnergy r x = 0 := sum_eq_zero fun i hi ↦ by simp [hf i (mem_range.mp hi)]
    simp [B1,U1,gap1,gap,rad1,radius,hd,hx,hy,hx',hy',he,dir,endpoint,phi1_zero]

end Saddle.Hard
