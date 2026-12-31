import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Resisting oracle for two independent orthogonal changes of coordinates

A prefix of length k contains coordinates 0 through k−1. The input hypotheses
are nested prefix subspaces with a fresh direction at each query and a
one-step support property of the canonical field. We construct all changes
of basis using reflections. Queries and the output are unrestricted functions
of previous queries, values and full vector replies.
-/

noncomputable section
namespace Saddle.Resisting
open Submodule
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Rotate a query into a larger subspace without altering the previously fixed columns. -/
theorem align [FiniteDimensional ℝ E] {U V : Submodule ℝ E} (huv : U < V)
    (R : E ≃ₗᵢ[ℝ] E) (x : E) :
    ∃ S : E ≃ₗᵢ[ℝ] E, (∀ a ∈ U, S a = R a) ∧ S.symm x ∈ V := by
  obtain ⟨y, hy, hn⟩ : ∃ y ∈ V, y ∉ U := by
    by_contra! h
    exact huv.not_ge (fun _ hx ↦ h _ hx)
  obtain ⟨a, ha, e, he, hay⟩ := U.exists_add_mem_mem_orthogonal y
  have hev : e ∈ V := by
    rw [hay] at hy
    simpa only [add_sub_cancel_left] using V.sub_mem hy (huv.le ha)
  have he0 : e ≠ 0 := by
    intro hz
    rw [hay, hz, add_zero] at hn
    exact hn ha
  obtain ⟨u, hu, v, hv, hx⟩ := U.exists_add_mem_mem_orthogonal (R.symm x)
  let w := (‖v‖ / ‖e‖) • e
  have hw : w ∈ Uᗮ := Uᗮ.smul_mem _ he
  have hnw : ‖v‖ = ‖w‖ := by
    unfold w
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr he0)]
  let W := (ℝ ∙ (v - w))ᗮ
  have fix (b : E) (hb : b ∈ U) : W.reflection b = b := by
    apply reflection_mem_subspace_eq_self
    exact mem_orthogonal_singleton_iff_inner_left.mpr ((U.mem_orthogonal _).mp
      (Uᗮ.sub_mem hv hw) b hb)
  refine ⟨W.reflection.trans R, fun b hb ↦ by rw [LinearIsometryEquiv.trans_apply, fix b hb], ?_⟩
  change W.reflection (R.symm x) ∈ V
  have hwv : W.reflection v = w := reflection_sub hnw
  rw [hx, map_add, fix u hu, hwv]
  exact V.add_mem (huv.le hu) (V.smul_mem _ hev)

/-- Both players use copies of the same ambient space, with the Euclidean product norm. -/
abbrev Point (E : Type*) := WithLp 2 (E × E)

/-- Orthogonal maps for each of the two players. -/
abbrev Bases (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  (E ≃ₗᵢ[ℝ] E) × (E ≃ₗᵢ[ℝ] E)

def rotate (R : Bases E) : Point E ≃ₗᵢ[ℝ] Point E :=
  LinearIsometryEquiv.withLpProdCongr 2 R.1 R.2

def Supported (U : Submodule ℝ E) (z : Point E) : Prop := z.fst ∈ U ∧ z.snd ∈ U

def Agree (U : Submodule ℝ E) (S R : Bases E) : Prop :=
  ∀ a ∈ U, S.1 a = R.1 a ∧ S.2 a = R.2 a

theorem Agree.apply {U : Submodule ℝ E} {S R : Bases E} (h : Agree U S R)
    {z : Point E} (hz : Supported U z) : rotate S z = rotate R z := by
  change WithLp.toLp 2 (S.1 z.fst, S.2 z.snd) = WithLp.toLp 2 (R.1 z.fst, R.2 z.snd)
  rw [(h _ hz.1).1, (h _ hz.2).2]

theorem align_pair [FiniteDimensional ℝ E] {U V : Submodule ℝ E} (huv : U < V)
    (R : Bases E) (z : Point E) :
    ∃ S, Agree U S R ∧ Supported V ((rotate S).symm z) := by
  obtain ⟨A, ha, hx⟩ := align huv R.1 z.fst
  obtain ⟨B, hb, hy⟩ := align huv R.2 z.snd
  exact ⟨(A, B), fun t ht ↦ ⟨ha t ht, hb t ht⟩, hx, hy⟩

/-- Each record contains the query, function value and full field in physical coordinates. -/
abbrev History (E : Type*) := List (Point E × ℝ × Point E)

variable (f : Point E → ℝ) (H : Point E → Point E) (ask : History E → Point E)

def reply (R : Bases E) (q : Point E) : ℝ × Point E :=
  let z := (rotate R).symm q
  (f z, rotate R (H z))

/-- The most recent record comes first. A method that stops early can pad its queries
and ignore the padding in the output function. -/
def history (R : Bases E) : ℕ → History E
  | 0 => []
  | t + 1 =>
    let past := history R t
    let q := ask past
    (q, reply f H R q) :: past

theorem reply_eq {U : Submodule ℝ E} {S R : Bases E} (h : Agree U S R)
    (q : Point E) (hq : Supported U ((rotate R).symm q))
    (hg : Supported U (H ((rotate R).symm q))) :
    reply f H S q = reply f H R q := by
  have he : (rotate S).symm q = (rotate R).symm q := by
    rw [LinearIsometryEquiv.symm_apply_eq, h.apply hq, LinearIsometryEquiv.apply_symm_apply]
  unfold reply
  rw [he]
  exact congrArg (fun v ↦ (f ((rotate R).symm q), v)) (h.apply hg)

variable (P : ℕ → Submodule ℝ E) (T : ℕ)

/-- At the t-th query, a fresh direction in each player's prefix is available.
The next prefix can contain the response. No restriction is imposed on the query. -/
def Prefixes : Prop :=
  ∀ t < T, P (2 * t) < P (2 * t + 1) ∧ P (2 * t + 1) ≤ P (2 * (t + 1))

/-- The part of the one-step support hypothesis needed by a budget of T calls. -/
def Chain : Prop :=
  ∀ t < T, ∀ z, Supported (P (2 * t + 1)) z → Supported (P (2 * (t + 1))) (H z)

/-- The adversary constructs a pair of rotations whose transcript is independent of
the completion beyond the first 2t coordinates. The induction includes zero calls. -/
theorem stabilize [FiniteDimensional ℝ E] (hp : Prefixes P T) (hc : Chain H P T)
    (t : ℕ) (ht : t ≤ T) :
    ∃ R, ∀ S, Agree (P (2 * t)) S R → history f H ask S t = history f H ask R t := by
  induction t with
  | zero =>
    exact ⟨(LinearIsometryEquiv.refl ℝ E, LinearIsometryEquiv.refl ℝ E), fun _ _ ↦ rfl⟩
  | succ t ih =>
    obtain ⟨R, hold⟩ := ih (Nat.le_of_succ_le ht)
    obtain ⟨h1, h2⟩ := hp t ht
    obtain ⟨V, hV, hq⟩ := align_pair h1 R (ask (history f H ask R t))
    refine ⟨V, fun S hS ↦ ?_⟩
    have hSR : Agree (P (2 * t)) S R := by
      intro a ha
      obtain ⟨hx, hy⟩ := hS a (h2 (h1.le ha))
      exact ⟨hx.trans (hV a ha).1, hy.trans (hV a ha).2⟩
    have he := (hold S hSR).trans (hold V hV).symm
    rw [← hold V hV] at hq
    have hr := reply_eq f H hS (ask (history f H ask V t))
      ⟨h2 hq.1, h2 hq.2⟩ (hc t ht _ hq)
    simp only [history, he, hr]

variable [FiniteDimensional ℝ E]

/-- Reflection in each fixed prefix negates every unobserved coordinate. -/
def flip (U : Submodule ℝ E) (R : Bases E) : Bases E :=
  (U.reflection.trans R.1, U.reflection.trans R.2)

theorem flip_agrees (U : Submodule ℝ E) (R : Bases E) : Agree U (flip U R) R := by
  intro a ha
  have he := reflection_mem_subspace_eq_self ha
  exact ⟨congrArg R.1 he, congrArg R.2 he⟩

/-- The two-player component orthogonal to the known prefix. -/
def tail (U : Submodule ℝ E) (p : Point E) : Point E :=
  WithLp.toLp 2 (p.fst - U.starProjection p.fst, p.snd - U.starProjection p.snd)

theorem flip_difference (U : Submodule ℝ E) (R : Bases E) (p : Point E) :
    rotate R p - rotate (flip U R) p = rotate R ((2 : ℝ) • tail U p) := by
  have aux (A : E ≃ₗᵢ[ℝ] E) (x : E) :
      A x - A (U.reflection x) = A ((2 : ℝ) • (x - U.starProjection x)) := by
    rw [← map_sub, reflection_apply, two_smul, two_smul]
    congr 1
    abel
  change WithLp.toLp 2 (R.1 p.fst - R.1 (U.reflection p.fst),
    R.2 p.snd - R.2 (U.reflection p.snd)) =
    WithLp.toLp 2 (R.1 ((2 : ℝ) • (p.fst - U.starProjection p.fst)),
      R.2 ((2 : ℝ) • (p.snd - U.starProjection p.snd)))
  rw [aux, aux]

/-- Both completions are fixed instances with exactly the same entire history. -/
theorem two_completions (hp : Prefixes P T) (hc : Chain H P T) (p : Point E) :
    ∃ R S, history f H ask S T = history f H ask R T ∧
      ‖rotate R p - rotate S p‖ = 2 * ‖tail (P (2 * T)) p‖ := by
  obtain ⟨R, hr⟩ := stabilize f H ask P T hp hc T le_rfl
  refine ⟨R, flip (P (2 * T)) R, hr _ (flip_agrees _ _), ?_⟩
  rw [flip_difference, LinearIsometryEquiv.norm_map, norm_smul,
    Real.norm_of_nonneg (by norm_num)]

/-- Deterministic lower bound. The output need not be a query or belong to any prefix. -/
theorem resisting_oracle (hp : Prefixes P T) (hc : Chain H P T)
    (p : Point E) (out : History E → Point E) :
    ∃ R, ‖tail (P (2 * T)) p‖ ≤ ‖out (history f H ask R T) - rotate R p‖ := by
  obtain ⟨R, S, he, hd⟩ := two_completions f H ask P T hp hc p
  let z := out (history f H ask R T)
  have ht := norm_add_le (rotate R p - z) (z - rotate S p)
  rw [sub_add_sub_cancel, hd, norm_sub_rev (rotate R p) z] at ht
  by_cases h : ‖tail (P (2 * T)) p‖ ≤ ‖z - rotate R p‖
  · exact ⟨R, h⟩
  · refine ⟨S, ?_⟩
    rw [he]
    change ‖tail (P (2 * T)) p‖ ≤ ‖z - rotate S p‖
    linarith only [ht, h]

/-- Independent positive scalar weights can be implemented by scaling the players. -/
def scale (a b : ℝ) (z : Point E) : Point E := WithLp.toLp 2 (a • z.fst, b • z.snd)

omit [FiniteDimensional ℝ E] in
theorem scale_norm (a b : ℝ) (z : Point E) :
    ‖scale a b z‖ ^ 2 = a ^ 2 * ‖z.fst‖ ^ 2 + b ^ 2 * ‖z.snd‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖a • z.fst‖ ^ 2 + ‖b • z.snd‖ ^ 2 = _
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private theorem scale_tail (a b : ℝ) (U : Submodule ℝ E) (p : Point E) :
    tail U (scale a b p) = scale a b (tail U p) := by
  change WithLp.toLp 2 (a • p.fst - U.starProjection (a • p.fst),
    b • p.snd - U.starProjection (b • p.snd)) =
    WithLp.toLp 2 (a • (p.fst - U.starProjection p.fst), b • (p.snd - U.starProjection p.snd))
  rw [map_smul, map_smul, smul_sub, smul_sub]

omit [FiniteDimensional ℝ E] in
private theorem scale_error (a b : ℝ) (R : Bases E) (p z : Point E) :
    scale a b z - rotate R (scale a b p) = scale a b (z - rotate R p) := by
  change WithLp.toLp 2 (a • z.fst - R.1 (a • p.fst), b • z.snd - R.2 (b • p.snd)) =
    WithLp.toLp 2 (a • (z.fst - R.1 p.fst), b • (z.snd - R.2 p.snd))
  rw [map_smul, map_smul, smul_sub, smul_sub]

/-- Take a and b to be the square roots of the two weights. -/
theorem weighted_resisting_oracle (hp : Prefixes P T) (hc : Chain H P T)
    (p : Point E) (out : History E → Point E) (a b : ℝ) :
    ∃ R, ‖scale a b (tail (P (2 * T)) p)‖ ≤
      ‖scale a b (out (history f H ask R T) - rotate R p)‖ := by
  obtain ⟨R, hr⟩ := resisting_oracle f H ask P T hp hc (scale a b p) (fun u ↦ scale a b (out u))
  exact ⟨R, by simpa only [scale_tail, scale_error] using hr⟩

/-! ## Coordinate flags -/

/-- Prefix of length k in the canonical basis, starting at index zero. -/
def coordPrefix (d k : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) where
  carrier := {x | ∀ j : Fin d, k ≤ j.val → x j = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := by
    intro x y hx hy j hj
    change x j + y j = 0
    rw [hx j hj, hy j hj, add_zero]
  smul_mem' := by
    intro c x hx j hj
    change c • x j = 0
    rw [hx j hj, smul_zero]

theorem prefix_mono (d : ℕ) : Monotone (coordPrefix d) :=
  fun _ _ h _ hx i hi ↦ hx i (h.trans hi)

theorem coordinate_prefixes {d : ℕ} (hT : 2 * T ≤ d) : Prefixes (coordPrefix d) T := by
  intro t ht
  refine ⟨lt_of_le_not_ge (prefix_mono d (by omega)) ?_, prefix_mono d (by omega)⟩
  intro h
  let j : Fin d := ⟨2 * t, by omega⟩
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  have hv : v ∈ coordPrefix d (2 * t + 1) := by
    intro i hi
    have hij : i ≠ j := by
      intro he
      rw [he] at hi
      change 2 * t + 1 ≤ 2 * t at hi
      omega
    simp [v, hij]
  have hz : v j = 0 := h hv j le_rfl
  simp [v] at hz

/-- Orthogonal tails and the natural-number sums used by the chain estimates agree. -/
theorem projected_tail_sq {d : ℕ} (k : ℕ) (x : ℕ → ℝ) (v : EuclideanSpace ℝ (Fin d))
    (hx : ∀ i : Fin d, v i = x i.val) :
    ‖v - (coordPrefix d k).starProjection v‖ ^ 2 = ∑ i ∈ Finset.Ico k d, x i ^ 2 := by
  let U := coordPrefix d k
  have hi : Finset.Ico k d = (Finset.range d).filter (fun i ↦ k ≤ i) := by
    ext
    simp [and_comm]
  rw [EuclideanSpace.real_norm_sq_eq, hi, Finset.sum_filter,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ if k ≤ i then x i ^ 2 else 0) d]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hk : k ≤ i.val
  · have hm : U.starProjection v ∈ U := (U.orthogonalProjectionOnto v).property
    change (v i - U.starProjection v i) ^ 2 = _
    rw [hm i hk, sub_zero, hx, if_pos hk]
  · have hs : EuclideanSpace.single i (1 : ℝ) ∈ U := by
      intro j hj
      have hji : j ≠ i := fun e ↦ hk (e ▸ hj)
      simp [hji]
    have hzero := (U.mem_orthogonal _).mp (sub_starProjection_mem_orthogonal v) _ hs
    rw [EuclideanSpace.inner_single_left, map_one, one_mul] at hzero
    rw [if_neg hk]
    change ((v - U.starProjection v) i) ^ 2 = 0
    rw [hzero]
    norm_num

/-- In coordinates the only structural hypothesis on oracle replies is the support
property. The target p is the canonical saddle point in applications. -/
theorem coordinate_lower_bound {d : ℕ} (hT : 2 * T ≤ d)
    (f : Point (EuclideanSpace ℝ (Fin d)) → ℝ)
    (H : Point (EuclideanSpace ℝ (Fin d)) → Point (EuclideanSpace ℝ (Fin d)))
    (ask out : History (EuclideanSpace ℝ (Fin d)) → Point (EuclideanSpace ℝ (Fin d)))
    (hc : Chain H (coordPrefix d) T)
    (p : Point (EuclideanSpace ℝ (Fin d))) (x y : ℕ → ℝ)
    (hx : ∀ i : Fin d, p.fst i = x i.val) (hy : ∀ i : Fin d, p.snd i = y i.val) :
    ∃ R, (∑ i ∈ Finset.Ico (2 * T) d, x i ^ 2) + (∑ i ∈ Finset.Ico (2 * T) d, y i ^ 2) ≤
      ‖out (history f H ask R T) - rotate R p‖ ^ 2 := by
  obtain ⟨R, hr⟩ := resisting_oracle f H ask (coordPrefix d) T
    (coordinate_prefixes T hT) hc p out
  refine ⟨R, ?_⟩
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hr 2
  rw [WithLp.prod_norm_sq_eq_of_L2] at hsq
  rw [← projected_tail_sq (2 * T) x p.fst hx, ← projected_tail_sq (2 * T) y p.snd hy]
  exact hsq

/-- The strict tail-energy margin excludes the prescribed relative accuracy
for at least one fixed rotation, even when starting from the known origin. -/
theorem relative_failure {d : ℕ} (hT : 2 * T ≤ d)
    (f : Point (EuclideanSpace ℝ (Fin d)) → ℝ)
    (H : Point (EuclideanSpace ℝ (Fin d)) → Point (EuclideanSpace ℝ (Fin d)))
    (ask out : History (EuclideanSpace ℝ (Fin d)) → Point (EuclideanSpace ℝ (Fin d)))
    (hc : Chain H (coordPrefix d) T)
    (p : Point (EuclideanSpace ℝ (Fin d))) (x y : ℕ → ℝ)
    (hx : ∀ i : Fin d, p.fst i = x i.val) (hy : ∀ i : Fin d, p.snd i = y i.val)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hbig : ε ^ 2 * ((∑ i ∈ Finset.range d, x i ^ 2) + (∑ i ∈ Finset.range d, y i ^ 2)) <
      (∑ i ∈ Finset.Ico (2 * T) d, x i ^ 2) + (∑ i ∈ Finset.Ico (2 * T) d, y i ^ 2)) :
    ∃ R, ε * ‖rotate R p‖ < ‖out (history f H ask R T) - rotate R p‖ := by
  obtain ⟨R, hr⟩ := coordinate_lower_bound T hT f H ask out hc p x y hx hy
  refine ⟨R, ?_⟩
  rw [← sq_lt_sq₀ (by positivity) (by positivity), mul_pow, LinearIsometryEquiv.norm_map,
    WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [hx, hy, Fin.sum_univ_eq_sum_range (fun i ↦ x i ^ 2),
    Fin.sum_univ_eq_sum_range (fun i ↦ y i ^ 2)]
  exact hbig.trans_le hr

end Saddle.Resisting

