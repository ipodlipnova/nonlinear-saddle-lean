import Saddle.TraceResidual
import Saddle.TwoTerms

noncomputable section
namespace Saddle.Oracle.Trace
open Saddle.Energy Saddle.Budgets
variable {U Ω S T V W : Type} [TopologicalSpace U] [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace V] [TopologicalSpace W]
variable {O : System Ω U} {K D R : Bill} {P Q M N c s t : ℝ} {a b : Bool} {d : ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Reads (p : S → Term O E P K) : Prop where
  get : ∀ {A : Type} [TopologicalSpace A] {f : A → S} {z : A → E}, Continuous f → Continuous z →
    Read O K (fun a w ↦ ((p (f a)).fn w).grad (z a))

variable {p : S → Term O E P K} {q : S → Term O E Q D}

namespace Reads
theorem pre (hp : Reads p) {f : T → S} (hf : Continuous f) :
    Reads (fun x ↦ p (f x)) :=
  ⟨fun hg hz ↦ hp.get (hf.comp hg) hz⟩

theorem zero (O : System Ω U) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Reads (fun _ : S ↦ Term.zero O E) :=
  ⟨fun _ _ ↦ Read.free O (v := fun _ ↦ (0:E)) continuous_const⟩

theorem divide (hp : Reads p) (m : ℝ) (hm : 0 < m) {δ : S → E} (hd : Continuous δ) :
    Reads (fun a ↦ (p a).divide m hm (δ a)) := by
  constructor
  intro A _ f z hf hz
  exact (hp.get hf hz).map (fun x ↦ m⁻¹ • x.2 + δ (f x.1)) (by fun_prop)

theorem ridge (hp : Reads p) : Reads (fun a ↦ (p a).ridge) := by
  constructor
  intro A _ f z hf hz
  exact (hp.get hf hz).map (fun x ↦ z x.1 + x.2) (by fun_prop)

theorem select (hp : Reads p) (I : Residual.Ids) (i : Id) (m : ℝ) (hm : 0 < m)
    {δ : S → E} (hd : Continuous δ) : Reads (fun a ↦ (p a).select I i m hm (δ a)) := by
  constructor
  intro A _ f z hf hz
  by_cases hi : i ∈ I
  · simp only [Term.select,mask,if_pos hi]
    exact (hp.divide m hm hd).get hf hz
  · simp only [Term.select,mask,if_neg hi]
    exact ((zero O E).divide m hm hd).get hf hz

theorem iteration (hp : Reads p) (B : ℝ) {u : S → E} (hu : Continuous u) (k : ℕ) :
    Read O (scale k K) (fun a w ↦ singleIterate ((p a).fn w) B (u a) k) := by
  induction k with
  | zero =>
    have he : scale (↑(0:ℕ)) K = 0 := by ext; simp [scale]
    rw [he]
    exact Read.free O (hu.prodMk hu)
  | succ k ih =>
    have he : scale (↑(k+1:ℕ)) K = scale k K + K := by ext; simp [scale, add_mul]
    rw [he]
    apply Gets.bind ih
    let i := (k+1 : ℝ)
    let A := mass (k+1)
    let b := fun v : S × (E × E) ↦ A⁻¹ • ((A-i) • v.2.1 + i • v.2.2)
    have hb : Continuous b := by unfold b; fun_prop
    apply Gets.map (hp.get continuous_fst hb) (fun x ↦
      let y := (1+B)⁻¹ • (B • b x.1 - x.2)
      (y, x.1.2.2 - (2*B)⁻¹ • (i • (y+x.2)))) (by fun_prop)
    rintro ⟨a,v⟩ w g hg hv
    dsimp only at *
    subst g
    subst v
    rfl

theorem halve [Nonempty S] (hp : Reads p) :
    Halves O (scale (H₁ * weight P) K) fun a w x ↦ x + ((p a).fn w).grad x := by
  let B := 64 * (weight P)^2
  obtain ⟨a₀⟩ := ‹Nonempty S›
  have hn := weight_one (p a₀).pos
  have hB : 0 < B := by unfold B; exact mul_pos (by norm_num) (pow_pos (by linarith) _)
  apply Gets.weaken (b := scale (steps (weight P)) K)
  · apply Gets.map ((hp.pre (continuous_fst (Y := E))).iteration B continuous_snd
      (steps (weight P))) (fun x ↦ x.2.1) (by fun_prop)
    rintro ⟨a,u⟩ w v hv r hr
    subst v
    apply single_contraction _ _ _ (eq_neg_of_add_eq_zero_left hr) hB
    · rw [(p a).level]
      unfold B weight
      rw [Real.sq_sqrt (by linarith [(p a).pos] : 0 ≤ 1 + P)]
      linarith
    · exact Nat.le_ceil _
  · intro i
    exact mul_le_mul_of_nonneg_right (one_function (p a₀).pos) ((p a₀).fee i)
end Reads

end Saddle.Oracle.Trace

