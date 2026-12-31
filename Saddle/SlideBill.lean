import Saddle.SlideTree
import Saddle.SlideModelList

/-!
# Exact prices of the evaluated oracle tree

The same run that produces the numerical answer incurs the cumulative
products in (95), separately for each sorted position.
-/

noncomputable section
namespace Saddle.Stochastic.Sliding
variable {X Ω : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

def Matches (s : Source Ω X) (Q : ℕ → X → X) (ω : Ω) (l : ℕ)
    (price : ℕ) (tree : Builder X) (alg : Solver Ω X) : Prop :=
  ∀ n r b H o a W,
    let z := alg n r b H o a W
    Tree.eval s Q ω l (tree n r b H (o ω) (a ω) (W ω)) =
      ((z.1 ω, z.2 ω),price,2*price)

theorem matches_iterate {s : Source Ω X} {Q : ℕ → X → X} {ω : Ω} {l j : ℕ}
    {p : Pair X} {c : ℕ} {tree : Builder X} {alg : Solver Ω X}
    (hQ : Q j = p.Q) (ih : Matches s Q ω l c tree alg) (length i : ℕ) :
    Matches s Q ω l (i * ((if l = j then 1 else 0)+c))
      (fun n r b H o a W ↦ requests j p length tree n r b H o a W i)
      (fun n r b H o a W ↦ iterate s j p length alg n r b H o a W i) := by
  intro n r b H o a W
  induction i with
  | zero => simp [requests,Tree.eval,iterate,head]
  | succ i prev =>
    let z := iterate s j p length alg n r b H o a W i
    let V := z.1
    let m := z.2
    let t := n + i * (1+length)
    let r' := r*alpha i
    let η := stepSize p r b i
    let f := fun u ↦ shift r (alpha i) (o u) (m u)
    let A := fun u ↦ a u + s j t u (aff r' (f u) (V u 0)) +
      p.Q (V u 0) - η • V u 0
    have hh := ih (t+1) r' (b*w p.T) (H+η) f A (drop V)
    dsimp only [f,A,drop,V,z,m,t,r',η] at hh
    simp only [requests,Tree.eval_thenDo,prev,Tree.eval,hQ,iterate,correct]
    erw [hh,Nat.succ_mul i]
    dsimp only
    congr 2 <;> omega

theorem matches_solve (s : Source Ω X) {Q : ℕ → X → X} (ω : Ω) (l : ℕ)
    {ps : List (Pair X)} {j : ℕ} (h : Agrees Q ps j) :
    Matches s Q ω l (charges ps j l) (build ps j) (solve s ps j) := by
  induction ps generalizing j with
  | nil => intro n r b H o a W; rfl
  | cons p ps ih =>
    rw [Agrees] at h
    exact matches_iterate h.1 (ih h.2) (work ps) p.T

theorem charges_before (ps : List (Pair X)) {j l : ℕ} (h : l < j) : charges ps j l = 0 := by
  induction ps generalizing j with
  | nil => rfl
  | cons p ps ih => simp [charges,if_neg h.ne,ih (show l < j+1 by omega)]

theorem charges_after (ps : List (Pair X)) {j l : ℕ} (h : j + ps.length ≤ l) :
    charges ps j l = 0 := by
  induction ps generalizing j with
  | nil => rfl
  | cons p ps ih =>
    rw [List.length_cons] at h
    simp [charges,if_neg (show l ≠ j by omega),ih (show j+1+ps.length ≤ l by omega)]

open Finset in
theorem charges_ofFn {k : ℕ} (p : Fin k → Pair X) (T : ℕ → ℕ) (j : ℕ)
    (hT : ∀ i, (p i).T = T (j + i.val)) (i : Fin k) :
    count T j * charges (List.ofFn p) j (j + i.val) = count T (j + i.val + 1) := by
  induction k generalizing j with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    have hh : ∀ l : Fin k, (p l.succ).T = T (j+1+l.val) := by
      intro l
      rw [hT,Fin.val_succ,Nat.add_right_comm j 1 l.val,Nat.add_assoc]
    have hc : count T (j+1) = count T j * (p 0).T := by
      rw [count,count,prod_range_succ,hT,Fin.val_zero,Nat.add_zero]
    rw [List.ofFn_succ,charges]
    refine Fin.cases ?_ (fun l ↦ ?_) i
    · simp [charges_before (j := j+1) (l := j) _ (by omega),hc]
    · rw [Fin.val_succ, if_neg (by omega), zero_add, ← mul_assoc, ← hc]
      convert! ih (fun l ↦ p l.succ) (j+1) hh l using 2 <;> congr 1 <;> omega

/-- Operator table read only through the specified oracle. -/
def operatorTable : List (Pair X) → ℕ → X → X
  | [], _ => 0
  | p :: _, 0 => p.Q
  | _ :: ps, j+1 => operatorTable ps j

theorem agrees_table (ps : List (Pair X)) : Agrees (operatorTable ps) ps 0 := by
  suffices ∀ (qs : List (Pair X)) (Q : ℕ → X → X) (j : ℕ),
      (∀ i, Q (j+i) = operatorTable qs i) → Agrees Q qs j from
    this ps _ 0 (fun i ↦ by rw [zero_add])
  intro qs
  induction qs with
  | nil => exact fun _ _ _ ↦ trivial
  | cons p qs ih =>
    intro Q j h
    rw [Agrees]
    refine ⟨h 0,ih Q (j+1) fun i ↦ ?_⟩
    rw [show j+1+i = j+(i+1) by omega,h,operatorTable]

/-- At every sample path the tree computes the output of slide and uses
precisely the prescribed cumulative count at every component. -/
theorem billed {k : ℕ} (p : Fin k → Pair X) (T : ℕ → ℕ)
    (hT : ∀ i, (p i).T = T i.val) (i : Fin k) (s : Source Ω X) (x : Ω → X)
    (n : ℕ) (ω : Ω) :
    let ps := List.ofFn p
    let z := Tree.eval s (operatorTable ps) ω i.val (build ps 0 n 1 1 0 0 0 (fun _ ↦ x ω))
    z.1.2 = slide s ps n x ω ∧ z.2 = (count T (i.val+1),2*count T (i.val+1)) := by
  have hc := charges_ofFn p T 0 (by simpa using hT) i
  have hz : count T 0 = 1 := by simp [count]
  simp only [hz,one_mul,zero_add] at hc
  have hm := matches_solve s ω i.val (agrees_table (List.ofFn p)) n 1 1 0 0 0 (fun u _ ↦ x u)
  rw [hc] at hm
  dsimp only
  erw [hm]
  exact ⟨rfl,rfl⟩

end Saddle.Stochastic.Sliding
