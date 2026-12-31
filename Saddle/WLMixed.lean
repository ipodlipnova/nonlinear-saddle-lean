import Saddle.WLBase

/-! Euclidean lower bound for the nonlinear chain.  The hidden-coordinate simulation is
independent of the point used to measure error.  We therefore run it with the original
payoff in normalized coordinates, but with the target in physical coordinates. -/
noncomputable section
namespace Saddle.Hard.Sample
open Real Filter Finset Saddle.Chain Saddle.Curvature
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle Saddle.Normalization
open scoped ENNReal

variable {d m T : ℕ} {a b c ε : ℝ} {B : Shape}

local instance WLMixedMS (n : ℕ) : MeasurableSpace (Pt n) := borel (Pt n)
local instance WLMixedBS (n : ℕ) : BorelSpace (Pt n) := ⟨rfl⟩

/-- Block scaling commutes with the two independent coordinate embeddings. -/
private theorem wl_plant (A : Params) (u : World d) (p : Pt (m+1)) :
    fromScaled A (rotate (identityBases d) (plant u p)) = plant u (fromScaled A p) := by
  have hw (τ : Perm d) (t : ℝ) (x : V (m+1)) :
      t • writePart τ x = writePart τ (t • x) := by
    apply PiLp.ext
    intro i
    simp only [writePart, PiLp.smul_apply, WithLp.ofLp_toLp]
    split <;> simp
  exact same_pair (hw u.1 _ p.fst) (hw u.2 _ p.snd)

/-- A positive scalar common to the energy of the whole profile and every suffix. -/
private theorem wl_suffix (A : Params) (D : Design) (k : ℕ) :
    mass k (fromScaled A (center D)) =
      ((1/√A.μx)^2+(1/√A.μy)^2)*∑ i ∈ Ico k (D.size+1), D.profile i^2 := by
  rw [mass, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := (mem_Ico.mp hi).2
  rw [col, dif_pos hi']
  change (1/√A.μx * D.profile i)^2 + (1/√A.μy * D.profile i)^2 = _
  ring

/-- A chain with a large tail also has a large tail in physical coordinates. -/
private theorem wl_tail (A : Params) (D : Design) (he : 0 < ε) (hu : ε ≤ 1/2)
    (hN : D.N = blocks D.n ε) :
    let T := Chain.budget D.n ε D.r
    let p := fromScaled A (center D)
    T ≤ D.size ∧ 0 < ‖p‖ ∧ 2*ε^2*‖p‖^2 < mass (2*T) p := by
  intro T p
  obtain ⟨_,hk,_,hs⟩ := Chain.hidden_tail D.hn he hu D.rp
  rw [← hN] at hk hs
  change 2*T ≤ D.size at hk
  change 2*ε^2*(∑ i ∈ range (D.size+1), D.profile i^2) <
    ∑ i ∈ Ico (2*T) (D.size+1), D.profile i^2 at hs
  have hp : 0 < ‖p‖ := by
    apply norm_pos_iff.mpr
    intro h
    have hz : toScaled A p = 0 := by rw [h]; apply same_pair <;> simp [toScaled,pair]
    unfold p at hz
    rw [round_trip] at hz
    exact (norm_pos_iff.mp (center_pos D)) hz
  refine ⟨by omega,hp,?_⟩
  have h := wl_suffix A D 0
  simp only [mass,Nat.Ico_zero_eq_range,energy] at h
  have hx := A.hx
  have hy := A.hy
  unfold p
  rw [h,wl_suffix,mul_left_comm]
  exact mul_lt_mul_of_pos_left hs (by positivity)

/-- The responses are transported to the original coordinates by the same oracle
simulation as for the weighted distance. The output is read without rescaling. -/
private theorem wl_physical (J : World d → Pt d → ℝ) (p : Pt (m+1))
    (hd : m+1 ≤ d) (hp : 0 < ‖fromScaled B.params p‖)
    (sm : ∀ u, CurvatureOK a b c (J u))
    (hs : ∀ u, localSaddle (J u) (plant u p))
    (hx : a ≤ B.Lx/B.μx) (hy : b ≤ B.Ly/B.μy)
    (hz : c ≤ B.Lxy/√(B.μx*B.μy)) (hc : 0 ≤ c)
    (hf : ∀ ask out : History (V d) → Pt d, 99/100 ≤ (law d).real
      {u | 11/10*(ε*‖fromScaled B.params p‖) <
        errorOf T (fun v ↦ answer (J v)) (fun v ↦ plant v (fromScaled B.params p)) ask out u}) :
    HasRadius B ε T := by
  let R := identityBases d
  have good (u : World d) : Good (B.Lx/B.μx) (B.Ly/B.μy) (B.Lxy/√(B.μx*B.μy))
      (payoff (J u)) (gx (J u)) (gy (J u)) :=
    let hg := lift_control (sm u) hc
    ⟨hg.sm,hg.x.relax hx hz,hg.y.relax hy hz⟩
  let w := fun u ↦ (good u).realize R
  let v := fun u : World d ↦ plant u (fromScaled B.params p)
  refine ⟨d,_,hp,World d,inferInstance,law d,inferInstance,⟨⟨w,v,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · intro u
    have hs' := good_saddle (good u) R _ (zero_at_local ((sm u).sm 2) (hs u))
    unfold R at hs'
    rw [wl_plant] at hs'
    exact hs'.unique.1
  · exact fun u ↦ realize_smooth (good u)
  · exact fun u ↦ plant_norm hd u _
  · exact measurable_from_prod_countable_right (fun u ↦ full_observable (w u))
  · exact measurable_of_countable v
  intro q _
  apply (hf (encode B q.ask) (q.predict T ∘ decode B)).trans
  refine measureReal_mono ?_
  intro u hu
  change 11/10*(ε*‖fromScaled B.params p‖) <
    ‖q.predict T (q.logbook (fullInfo (w u)) T) - v u‖
  change 11/10*(ε*‖fromScaled B.params p‖) < errorOf _ _ _ _ _ _ at hu
  rw [errorOf,as_history,Function.comp_apply,agree (good u) R] at hu
  rw [Rules.actual]
  exact hu

private theorem wl_family (D : Design) {θ ψ : ℝ} (hθ : 1 ≤ θ) (hψ : 1 ≤ ψ)
    (hs : 1 ≤ D.n*θ/ψ) (ht : 1 ≤ D.n*ψ/θ)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hN : D.N = blocks D.n ε)
    (hx : 3*D.diag θ ψ ≤ B.Lx/B.μx) (hy : 3*D.diag ψ θ ≤ B.Ly/B.μy)
    (hz : 3*D.mix ≤ B.Lxy/√(B.μx*B.μy)) :
    HasRadius B ε (Chain.budget D.n ε D.r) := by
  have hmix : 1 ≤ D.mix := by
    unfold Design.mix
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) D.hc.one) (by linarith [D.hn])
  have hg := D.good hθ hψ hs ht
  have hflat := flat_of_support hg (fun _ x y hx hy ↦
    ⟨D.support θ ψ x y hx hy,D.support ψ θ y x hy hx⟩)
  obtain ⟨H,hH,hw⟩ := radii hg (D.diag_ge hs) (D.diag_ge ht) hmix hflat (center D)
  obtain ⟨hη,hl⟩ := small_ok D H
  obtain ⟨A,hA,hc⟩ := hw _ hη
  obtain ⟨hT,hp,htail⟩ := wl_tail B.params D he he' hN
  obtain ⟨d,hd,hf⟩ := finite_family ((center_pos D).trans hA) hH hη hT he he'
    (residual (D.F θ ψ)) _ hp htail
  refine wl_physical _ _ hd hp (hc d hd) ?_ hx hy hz (by linarith) hf
  exact local_certificate hA hH hη hd hl (center_saddle D hθ hψ hs ht)

variable {C n : ℝ} {r : ℕ}

private theorem wl_design (hC : Bounds C) (hn : 16 ≤ n) (hr : 2 ≤ r)
    {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hs : 1 ≤ n*x/y) (ht : 1 ≤ n*y/x)
    (hu : C₀ C*(n*x/y)*r^2 ≤ B.Lx/B.μx)
    (hv : C₀ C*(n*y/x)*r^2 ≤ B.Ly/B.μy)
    (hw : C₁ C*n ≤ B.Lxy/√(B.μx*B.μy))
    (he : 0 < ε) (he' : ε ≤ 1/2) :
    HasRadius B ε (Chain.budget n ε r) := by
  let D : Design := ⟨r,blocks n ε,n,C,hr,hn,hC⟩
  refine wl_family D hx hy hs ht he he' rfl ?_ ?_ ?_
  · simpa only [Design.diag,Design.M,C₀,D,mul_assoc] using hu
  · simpa only [Design.diag,Design.M,C₀,D,mul_assoc] using hv
  · simpa only [Design.mix,C₁,D,mul_assoc] using hw

/-- Either the quadratic terms suffice or the mixed term gives a fixed-radius
hard distribution for the Euclidean metric on the original variables. -/
theorem wl_mixed : ∃ K : ℝ, 1 ≤ K ∧ ∀ (B : Shape) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    let a := B.Lx/B.μx
    let b := B.Ly/B.μy
    let c := B.Lxy/√(B.μx*B.μy)
    c*√(a*b) ≤ K^2*max (max a b) (c^2) ∨
    ∃ T : ℕ, √(c*√(a*b))*log (1/ε) ≤ K*((T:ℝ)+1) ∧ HasRadius B ε T := by
  obtain ⟨C,hC⟩ := exists_bounds
  have hp : 0 < C := lt_of_lt_of_le zero_lt_one hC.one
  have h0 : 0 < C₀ C := by unfold C₀;positivity
  have h1 : 0 < C₁ C := by unfold C₁;positivity
  let K := 1+16*C₁ C+4*C₀ C/C₁ C+8*√(8*C₀ C*C₁ C)
  have hk : 1 ≤ K := by
    unfold K
    have := div_pos h0 h1
    have ht : 0 < 4*C₀ C/C₁ C := by positivity
    linarith [sqrt_nonneg (8*C₀ C*C₁ C)]
  refine ⟨K,hk,?_⟩
  intro B ε he he' a b c
  have ha : 1 ≤ a := (one_le_div B.hx).mpr B.hLx
  have hb : 1 ≤ b := (one_le_div B.hy).mpr B.hLy
  have hc : 0 ≤ c := div_nonneg B.hxy (sqrt_nonneg _)
  have hs : max a b*min a b = a*b := max_mul_min a b
  have hmin : 0 < min a b := by rw [lt_min_iff];constructor <;> linarith
  have ht : 0 < 4*C₀ C/C₁ C := by positivity
  have hl : 16*C₁ C ≤ K^2 ∧ 4*C₀ C/C₁ C ≤ K^2 ∧ 8*√(8*C₀ C*C₁ C) ≤ K := by
    have hu : K ≤ K^2 := by nlinarith
    unfold K at *
    refine ⟨?_,?_,?_⟩ <;> linarith [sqrt_nonneg (8*C₀ C*C₁ C)]
  have hw := tune hmin (show min a b ≤ max a b from min_le_max) hc h0 h1
  rw [hs] at hw
  rcases hw with h|h|⟨n,r,θ,hn,hr,hθ,hθ',hA,hB,hC',hz⟩
  · exact Or.inl (h.trans (mul_le_mul hl.1 (le_max_left _ _)
      (zero_le_one.trans (ha.trans (le_max_left _ _))) (sq_nonneg _)))
  · exact Or.inl (h.trans (mul_le_mul hl.2.1 (le_max_right _ _) (sq_nonneg _) (sq_nonneg _)))
  right
  have hn' : 16 ≤ (n:ℝ) := by exact_mod_cast hn
  have hx : 1 ≤ (n:ℝ)*θ/1 := by nlinarith
  have hy : 1 ≤ (n:ℝ)*1/θ := by simpa using (one_le_div (by linarith : 0 < θ)).mpr hθ'
  have hu : C₀ C*(n*θ/1)*r^2 ≤ max a b := by rwa [div_one,← mul_assoc]
  have hv : C₀ C*(n*1/θ)*r^2 ≤ min a b := by rwa [mul_one,← mul_div_assoc,div_mul_eq_mul_div]
  have hexx : HasRadius B ε (Chain.budget n ε r) := by
    rcases le_total b a with h|h
    · rw [max_eq_left h] at hu
      rw [min_eq_right h] at hv
      exact wl_design hC hn' hr hθ le_rfl hx hy hu hv hC' he he'
    · rw [max_eq_right h] at hu
      rw [min_eq_left h] at hv
      exact wl_design hC hn' hr le_rfl hθ hy hx hv hu hC' he he'
  refine ⟨_,?_,hexx⟩
  have hlog : 0 ≤ log (1/ε) := by linarith [log_half he he']
  have hu' := sqrt_le_sqrt hz
  rw [sqrt_mul (by positivity : 0 ≤ 8*C₀ C*C₁ C),sqrt_sq (by positivity)] at hu'
  apply (mul_le_mul_of_nonneg_right hu' hlog).trans
  rw [mul_assoc]
  have hu'' := Chain.budget_lower hn' he he' r
  exact (mul_le_mul_of_nonneg_left (show (n:ℝ)*r*log (1/ε) ≤ 8*((Chain.budget n ε r : ℝ)+1)
    by linarith) (sqrt_nonneg _)).trans (by
      rw [← mul_assoc,mul_comm _ (8:ℝ)]
      exact mul_le_mul_of_nonneg_right hl.2.2 (by positivity))

end Saddle.Hard.Sample

