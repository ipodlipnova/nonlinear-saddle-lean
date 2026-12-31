import Saddle.NoisyRun

/-!
# Recursive sliding on the full real Hilbert space

The comparator is fixed. An affine transform is encoded by a positive scale
and an offset. Multiplying the gap by the scale absorbs the reciprocal scale
in the transformed function. The prefix of linearized components has gradient
a + H • y at y, so its contribution to the scaled gap is a single pairing.
-/
noncomputable section
namespace Saddle.Stochastic.Sliding
open scoped RealInnerProductSpace
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

structure Pair (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] where
  f : X → ℝ
  g : X → X
  Q : X → X
  L : ℝ
  τ : ℝ
  M : ℝ
  V : ℝ
  d : ℝ
  T : ℕ
  hL : 0 ≤ L
  ht : 0 ≤ τ
  hm : 0 ≤ M
  hv : 0 ≤ V
  hd : 0 ≤ d
  hT : 0 < T
  active : 0 < L + τ + M
  silent : τ = 0 → V = 0
  lower : ∀ u v, f v + ⟪g v, u - v⟫ ≤ f u
  upper : ∀ y v, f y ≤ f v + ⟪g v, y - v⟫ + L / 2 * ‖y - v‖ ^ 2 + d
  monotone : ∀ y u, 0 ≤ ⟪Q y - Q u, y - u⟫
  lip : ∀ x y, ‖Q x - Q y‖ ≤ M * ‖x - y‖

def mix (t : ℝ) (x m : X) := t • x + (1-t) • m
def aff (r : ℝ) (o x : X) := r • x + o
def shift (r t : ℝ) (o m : X) := r • ((1-t) • m) + o

theorem mix_aff (r t : ℝ) (o x m : X) :
    aff (r*t) (shift r t o m) x = mix t (aff r o x) (aff r o m) := by
  unfold mix aff shift
  module

theorem aff_mix (r t : ℝ) (o x m : X) :
    aff r o (mix t x m) = aff (r*t) (shift r t o m) x := by
  unfold mix aff shift
  module

def funcs : List (Pair X) → X → ℝ
  | [], _ => 0
  | p :: ps, x => p.f x + funcs ps x

def ops : List (Pair X) → X → X
  | [], _ => 0
  | p :: ps, x => p.Q x + ops ps x

theorem convex_funcs (ps : List (Pair X)) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (u m : X) :
    funcs ps (mix t u m) ≤ t * funcs ps u + (1-t) * funcs ps m := by
  induction ps with
  | nil => simp [funcs]
  | cons p ps ih =>
    let w := mix t u m
    have hu := mul_le_mul_of_nonneg_left (p.lower u w) ht
    have hm := mul_le_mul_of_nonneg_left (p.lower m w) (sub_nonneg.mpr ht')
    have he : t * ⟪p.g w, u - w⟫ + (1-t) * ⟪p.g w, m - w⟫ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
        show t • (u-w) + (1-t) • (m-w) = 0 by unfold w mix; module, inner_zero_right]
    simp only [funcs]
    unfold w at *
    linarith only [hu, hm, he, ih]

def pref (H : ℝ) (a u y : X) := ⟪a + H • y, y - u⟫

theorem pref_mix {H t : ℝ} (hH : 0 ≤ H) (ht : 0 ≤ t) (ht' : t ≤ 1) (a u y m : X) :
    pref H a u (mix t y m) ≤ t * pref H a u y + (1-t) * pref H a u m := by
  have hn := mul_nonneg (mul_nonneg hH (mul_nonneg ht (sub_nonneg.mpr ht')))
    (sq_nonneg ‖y-m‖)
  rw [norm_sub_sq_real] at hn
  simp only [pref, mix, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm y m, real_inner_self_eq_norm_sq]
  linarith only [hn]

def gap (ps : List (Pair X)) (r H : ℝ) (o a u y : X) : ℝ :=
  r * pref H (a + ops ps u) u y + funcs ps (aff r o y) - funcs ps (aff r o u)

/-- The affine change of coordinates at a node and the subsequent averaging. -/
theorem gap_mix (ps : List (Pair X)) {r H t : ℝ} (hr : 0 < r) (hH : 0 ≤ H)
    (ht : 0 < t) (ht' : t ≤ 1) (o a u y m : X) :
    gap ps r H o a u (mix t y m) ≤
      (1-t) * gap ps r H o a u m + gap ps (r*t) H (shift r t o m) a u y := by
  have h := mul_le_mul_of_nonneg_left (pref_mix hH ht.le ht' (a + ops ps u) u y m) hr.le
  have f := convex_funcs ps ht.le ht' (aff r o u) (aff r o m)
  unfold gap
  rw [aff_mix, mix_aff r t o u]
  linarith only [h, f]

end Saddle.Stochastic.Sliding
