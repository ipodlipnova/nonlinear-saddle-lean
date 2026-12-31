import Saddle.Construction

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Design
variable (D : Design)

theorem E_zero {x : Seq} {i : ℕ} (j : ℕ) (hi : i ≤ D.r)
    (hx : x (D.r*j+i) = 0) : D.E j x i = 0 := by
  by_cases he : i = D.r
  · subst i; simp [E,extract,Nat.mul_succ,hx]
  · simp [E,extract,he,hx]

theorem S_zero {x : Seq} {i : ℕ} (u : ℝ) (j : ℕ) (hi : i ≤ D.r)
    (hx : x (D.r*j+i) = 0) : D.S u j x i = 0 := by simp [S,D.E_zero j hi hx]

theorem diff_zero {r i : ℕ} {a : Seq} (h : a i = 0) (h' : a (i+1) = 0) :
    diff r a i = 0 := by simp [diff,scaled,h,h']

theorem edge_hidden {a b : Seq} {k j : ℕ}
    (hx : ∀ i ≤ D.r, k ≤ D.r*j+i → a i = 0)
    (hz : ∀ i ≤ D.r, D.r*j+i ≤ k → b i = 0) :
    ∀ i < D.r, diff D.r a i * diff D.r b i = 0 := by
  intro i hi
  by_cases he : k ≤ D.r*j+i
  · rw [diff_zero (hx _ hi.le he) (hx _ hi (by omega)),zero_mul]
  · rw [diff_zero (hz _ hi.le (by omega)) (hz _ hi (by omega)),mul_zero]

theorem propagate {x y z : Seq} {k : ℕ}
    (hx : ∀ i, k ≤ i → x i = 0) (hy : ∀ i, k ≤ i → y i = 0)
    (hz : ∀ i, i ≤ k → z i = 0) (u v : ℝ) : D.d1 u v x y z = 0 := by
  have hp (j : ℕ) : D.coeff u v j*x (D.r*j)*z (D.r*j) = 0 := by
    rcases le_total k (D.r*j) with h|h
    · simp [hx _ h]
    · simp [hz _ h]
  have hd (j : ℕ) : dotD D.r (D.E j x) (D.E j z) = 0 := by
    have hh := D.edge_hidden (a := D.E j x) (b := D.E j z) (j := j) (k := k)
      (fun i hi h ↦ D.E_zero j hi (hx _ h)) (fun i hi h ↦ D.E_zero j hi (hz _ h))
    exact sum_eq_zero fun i hi ↦ hh i (mem_range.mp hi)
  have he (j : ℕ) : B1 D.M D.r (D.S u j x) (D.S v j y) (D.S u j z) = 0 := by
    have h1 (i) (hi : i ≤ D.r) (h : k ≤ D.r*j+i) :=
      D.S_zero u j hi (hx _ h)
    have h2 (i) (hi : i ≤ D.r) (h : k ≤ D.r*j+i) :=
      D.S_zero v j hi (hy _ h)
    have h3 (i) (hi : i ≤ D.r) (h : D.r*j+i ≤ k) :=
      D.S_zero u j hi (hz _ h)
    apply B1_hidden
    refine ⟨D.edge_hidden h1 h3, ?_⟩
    by_cases h : k ≤ D.r*j
    · exact Or.inr ⟨h1 0 (by omega) (by omega), h2 0 (by omega) (by omega),
        h1 _ le_rfl (by omega),h2 _ le_rfl (by omega),
        fun i hi ↦ diff_zero (h1 i hi.le (by omega)) (h1 (i+1) hi (by omega))⟩
    · refine Or.inl ⟨h3 0 (by omega) (by omega), ?_⟩
      rcases le_total (D.r*j+D.r) k with h'|h'
      · exact Or.inl (h3 D.r le_rfl h')
      · exact Or.inr ⟨h1 _ le_rfl h',h2 _ le_rfl h'⟩
  simp only [d1,hz 0 (Nat.zero_le _),hp,hd,he,mul_zero,sum_const_zero,add_zero]

end Design
end Saddle.Hard
