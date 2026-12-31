import Saddle.Energy
import Saddle.Budgets
import Saddle.Normalization

/-! Conditional accuracy and three-oracle theorem for a sequence of certified stages.
Stage records and cost trees are inputs. This is not a proof of their realizability. -/
noncomputable section
namespace Saddle.Trace
open Real Saddle.Energy Saddle.Budgets Finset

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Endpoints of the actual recurrences. The solver can exchange players before
specifying its problem and supply the states in that fixed order. -/
inductive Stage (F : Problem X Y) : Pair X Y → Pair X Y → Prop where
  | outer (z : ℕ → State X Y) {n : ℝ} (hn : 1 ≤ n)
      (run : Run F (64*n^2) z (steps n)) (hu : (z 0).u = (z 0).b)
      (hv : (z 0).v = (z 0).y) :
      Stage F (WithLp.toLp 2 ((z 0).b, (z 0).y))
        (WithLp.toLp 2 ((z (steps n)).b, (z (steps n)).y))
  | base (hc : UnitCross F) (b : ℕ → Pair X Y)
      (hs : ∀ j < 12, ∃ v, Sections F (b j) v ∧
        b (j+1) = b j - (1/8:ℝ) • F.field v) :
      Stage F (b 0) (b 12)

variable {F : Problem X Y}

theorem dist_eq (z : State X Y) :
    ‖WithLp.toLp 2 (z.b,z.y) - F.saddle‖ = √(errorSq F z) := by
  rw [← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  rfl

theorem Stage.halves {x y : Pair X Y} (h : Stage F x y) :
    ‖y-F.saddle‖ ≤ ‖x-F.saddle‖ / 2 := by
  cases h with
  | outer z hn run hu hv =>
    rw [dist_eq, dist_eq]
    exact contraction_at_ceil hn run hu hv
  | base hc b hs => exact base_contraction hc b hs

def normμ (μx μy : ℝ) (x : X) (y : Y) := √(μx * ‖x‖^2 + μy * ‖y‖^2)
def scaled (μx μy : ℝ) (x : X) (y : Y) : Pair X Y :=
  WithLp.toLp 2 (√μx • x, √μy • y)

theorem normalized {μx μy : ℝ} (hx : 0 < μx) (hy : 0 < μy) (u x : X) (v y : Y) :
    ‖scaled μx μy x y - scaled μx μy u v‖ = normμ μx μy (x-u) (y-v) := by
  rw [← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  exact congrArg Real.sqrt (Normalization.scaled_error hx hy x u y v)

/-- From the same certified restarts and the three supplied cost trees,
obtain the original weighted accuracy and all three total counts. -/
theorem simultaneous {μx μy D E Lxy Lf Lg s t ε : ℝ} {a b : Bool}
    (hx : 0 < μx) (hy : 0 < μy) (hD : 0 ≤ D) (hE : 0 ≤ E) (hL : 0 ≤ Lxy) (hε : 0 < ε)
    (hs : s = chosenS (D/μx) (E/μy) (Lxy/√(μx*μy)))
    (ht : t = chosenT (D/μx) (E/μy) (Lxy/√(μx*μy)))
    (x : ℕ → X) (y : ℕ → Y) (u : X) (v : Y)
    (hstar : F.saddle = scaled μx μy u v)
    (stages : ∀ i < restarts ε, Stage F (scaled μx μy (x i) (y i))
      (scaled μx μy (x (i+1)) (y (i+1))))
    (Nf Ng NG : ℕ → ℝ)
    (hf : ∀ i ∈ range (restarts ε), Calls (rank s t a b) (weight (Lf/μx - 1)) (Nf i))
    (hg : ∀ i ∈ range (restarts ε), Calls (rank s t a b) (weight (Lg/μy - 1)) (Ng i))
    (hG : ∀ i ∈ range (restarts ε), Calls (rank s t a b)
      (coupling s t (D/μx) (E/μy)) (NG i)) :
    let k := restarts ε
    normμ μx μy (x k-u) (y k-v) ≤ ε * normμ μx μy (x 0-u) (y 0-v) ∧
    ∑ i ∈ range k, Nf i ≤ k * (factor 4 * √(Lf/μx)) ∧
    ∑ i ∈ range k, Ng i ≤ k * (factor 4 * √(Lg/μy)) ∧
    ∑ i ∈ range k, NG i ≤ k * (3 * factor 4 * originalTarget μx μy D E Lxy) := by
  intro k
  have hc := fun i hi ↦ separation hx hy hD hE hL hs ht (hf i hi) (hg i hi) (hG i hi)
  refine ⟨?_, restart_calls (fun i hi ↦ (hc i hi).1),
    restart_calls (fun i hi ↦ (hc i hi).2.1), restart_calls (fun i hi ↦ (hc i hi).2.2)⟩
  let R (i : ℕ) := ‖scaled μx μy (x i) (y i) - F.saddle‖
  let R' (i : ℕ) := if i ≤ k then R i else 0
  have hr (i : ℕ) : 0 ≤ R' i := by unfold R'; split <;> simp [R]
  have half (i : ℕ) : R' (i+1) ≤ R' i / 2 := by
    by_cases hi : i < k
    · simp only [R', if_pos (show i + 1 ≤ k from hi), if_pos hi.le]
      exact (stages i hi).halves
    · have h := div_nonneg (hr i) (show (0:ℝ) ≤ 2 by norm_num)
      rw [show R' (i+1) = 0 by simp [R', show ¬ i+1 ≤ k by omega]]
      exact h
  have H := restart_accuracy hε R' (hr 0) half
  change R' k ≤ ε * R' 0 at H
  simpa only [R', if_pos le_rfl, if_pos (Nat.zero_le k), R, hstar, normalized hx hy] using H

end Saddle.Trace
