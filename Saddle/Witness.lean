import Saddle.Concrete
import Saddle.FullUpper
import Saddle.Quadratic

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

open Saddle.Resisting Saddle.Oracle
abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

structure SectionOK (a c : ℝ) (F : E → E → ℝ) (g : E → E → E) : Prop where
  diff : ∀ y x, HasGradientAt (fun z ↦ F z y) (g x y) x
  model : ∀ y, Normalization.Models (fun z ↦ F z y) (fun z ↦ g z y) 1 a
  cross : ∀ x y v, ‖g x y - g x v‖ ≤ c * ‖y-v‖

structure Good (a b c : ℝ) (F : E → E → ℝ) (g h : E → E → E) : Prop where
  sm : ∀ n : ℕ, ContDiff ℝ n (fun z : E × E ↦ F z.1 z.2)
  x : SectionOK a c F g
  y : SectionOK b c (fun y x ↦ -F x y) h

def fn (F : E → E → ℝ) (z : Point E) := F z.fst z.snd
def op (g h : E → E → E) (z : Point E) := pair (g z.fst z.snd) (h z.snd z.fst)

def Tail (d T : ℕ) (ε : ℝ) (x y : Seq) : Prop :=
  2*ε^2*((∑ i ∈ range d, x i ^2) + ∑ i ∈ range d, y i ^2) <
    (∑ i ∈ Ico (2*T) d, x i^2) + ∑ i ∈ Ico (2*T) d, y i^2

/-- All analytic and geometric requirements for one deterministic hard family. -/
def Witness (a b c ε : ℝ) (T : ℕ) : Prop :=
  ∃ (d : ℕ) (F : V d → V d → ℝ) (g h : V d → V d → V d) (p : Point (V d))
    (x y : Seq), Good a b c F g h ∧ op g h p = 0 ∧
    (∀ i : Fin d, p.fst i = x i.val) ∧ (∀ i : Fin d, p.snd i = y i.val) ∧
    2*T ≤ d ∧ Resisting.Chain (op g h) (coordPrefix d) T ∧ Tail d T ε x y

variable {a b c a' b' c' ε : ℝ} {T : ℕ}
theorem SectionOK.relax {F : E → E → ℝ} {g : E → E → E}
    (h : SectionOK a c F g) (ha : a ≤ a') (hc : c ≤ c') : SectionOK a' c' F g := by
  refine ⟨h.diff, fun y x z ↦ ⟨(h.model y x z).1,?_⟩,fun x y v ↦
    (h.cross x y v).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))⟩
  apply (h.model y x z).2.trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

theorem Witness.relax (h : Witness a b c ε T) (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    Witness a' b' c' ε T := by
  obtain ⟨d,F,g,k,p,x,y,hg,rest⟩ := h
  exact ⟨d,F,g,k,p,x,y,⟨hg.sm,hg.x.relax ha hc,hg.y.relax hb hc⟩,rest⟩

theorem Witness.swap (h : Witness a b c ε T) : Witness b a c ε T := by
  obtain ⟨d,F,g,k,p,x,y,hg,hr,hx,hy,hd,hc,ht⟩ := h
  refine ⟨d,fun u v ↦ -F v u,k,g,pair p.snd p.fst,y,x,
    ⟨fun n ↦ ((hg.sm n).comp (contDiff_snd.prodMk contDiff_fst)).neg,hg.y,?_⟩,
    ?_,hy,hx,hd,?_,?_⟩
  · simpa only [neg_neg] using hg.x
  · exact same_pair (congrArg (fun z : Point (V d) ↦ z.snd) hr)
      (congrArg (fun z : Point (V d) ↦ z.fst) hr)
  · intro j hj z hz
    have hu := hc j hj (pair z.snd z.fst) ⟨hz.2,hz.1⟩
    exact ⟨hu.2,hu.1⟩
  · unfold Tail at ht ⊢
    rw [add_comm, add_comm (∑ i ∈ Ico (2*T) d, y i^2)]
    exact ht

theorem Design.good (D : Design) {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hs : 1 ≤ D.n*u/v) (ht : 1 ≤ D.n*v/u) :
    Good (D.diag u v) (D.diag v u) D.mix (D.F u v) (D.grad u v) (D.grad v u) := by
  refine ⟨fun n ↦ D.sm_F u v contDiff_fst contDiff_snd,
    ⟨fun y x ↦ D.grad_at u v x y,D.models hu hv hs,D.grad_mixed hu hv⟩,?_⟩
  have he : (fun y x ↦ -D.F u v x y) = D.F v u := by
    funext y x; exact (D.swap _ _ _ _).symm
  rw [he]
  exact ⟨fun x y ↦ D.grad_at v u y x,D.models hv hu ht,D.grad_mixed hv hu⟩

theorem nonlinear {n θ C : ℝ} {r : ℕ} (hC : Bounds C) (hn : 16 ≤ n) (hr : 2 ≤ r)
    (hθ : 1 ≤ θ) (hθ' : θ ≤ n) (he : 0 < ε) (he' : ε ≤ 1/2) :
    Witness (40000*(100*C)*(n*θ)*r^2) (40000*(100*C)*(n/θ)*r^2) (3*C*n) ε
      (Chain.budget n ε r) := by
  let D : Design := ⟨r,Chain.blocks n ε,n,C,hr,hn,hC⟩
  have hs : 1 ≤ D.n*θ/1 := by change 1 ≤ n*θ/1; nlinarith
  have ht : 1 ≤ D.n*1/θ := by simpa using (one_le_div (by linarith : 0 < θ)).mpr hθ'
  have hg := D.good hθ le_rfl hs ht
  obtain ⟨_,hT,_,htail⟩ := Chain.hidden_tail hn he he' D.rp
  refine ⟨D.size+1,D.F θ 1,D.grad θ 1,D.grad 1 θ,pair D.target D.target,
    D.profile,D.profile,?_,?_,fun _ ↦ rfl,fun _ ↦ rfl,hT.trans (Nat.le_succ _),
    D.chain θ 1 _,?_⟩
  · simpa only [Design.diag,Design.mix,Design.M,D,div_one,mul_one] using hg
  · exact same_pair (D.exact_grad hθ le_rfl) (D.exact_grad le_rfl hθ)
  · simp only [Tail,Design.profile,Design.size,Design.ρ,D]
    change 2*ε^2*(∑ i ∈ range (r*Chain.blocks n ε+1),height (ratio n) r i ^2) <
      ∑ i ∈ Ico (2*Chain.budget n ε r) (r*Chain.blocks n ε+1),height (ratio n) r i ^2 at htail
    linarith only [htail]

end Saddle.Hard
