import Saddle.Residual

/-! A single adaptive first-order program. The instance is hidden in the reply function. -/
noncomputable section
namespace Saddle.Oracle

abbrev Id := Fin 3
abbrev Bill := Id → ℝ
abbrev Reply (U : Type) := Id → U → U
abbrev System (Ω U : Type) := Ω → Reply U

inductive Plan (U V : Type) where
  | done (v : V)
  | ask (i : Id) (point : U) (next : U → Plan U V)

variable {Ω U V W : Type}

namespace Plan

def run (o : Reply U) : Plan U V → V
  | .done v => v
  | .ask i z next => run o (next (o i z))

def count (o : Reply U) (a : Id) : Plan U V → ℕ
  | .done _ => 0
  | .ask i z next => (if a = i then 1 else 0) + count o a (next (o i z))

def bind (p : Plan U V) (q : V → Plan U W) : Plan U W :=
  match p with
  | .done v => q v
  | .ask i z next => .ask i z fun x ↦ bind (next x) q

@[simp] theorem run_bind (o : Reply U) (p : Plan U V) (q : V → Plan U W) :
    run o (bind p q) = run o (q (run o p)) := by
  induction p with
  | done => rfl
  | ask i z next ih => exact ih (o i z)

theorem count_bind (o : Reply U) (a : Id) (p : Plan U V) (q : V → Plan U W) :
    count o a (bind p q) = count o a p + count o a (q (run o p)) := by
  induction p with
  | done => simp [bind, count, run]
  | ask i z next ih => simp only [bind, count, run, ih, add_assoc]

end Plan

def Gets (O : System Ω U) (b : Bill) (P : Ω → V → Prop) : Prop :=
  ∃ p : Plan U V, ∀ w, P w (p.run (O w)) ∧ ∀ i, (p.count (O w) i : ℝ) ≤ b i

def Read (O : System Ω U) (b : Bill) (f : Ω → V) : Prop :=
  Gets O b fun w v ↦ v = f w

def price (i : Id) : Bill := fun a ↦ if a = i then 1 else 0

def scale (k : ℝ) (b : Bill) : Bill := fun a ↦ k * b a

variable {O : System Ω U} {b d : Bill} {P : Ω → V → Prop} {Q : Ω → W → Prop}

theorem Gets.pure (v : V) (h : ∀ w, P w v) : Gets O 0 P := by
  exact ⟨.done v, fun w ↦ ⟨h w, by simp [Plan.count]⟩⟩

theorem Gets.weaken (h : Gets O b P) (hb : b ≤ d) : Gets O d P := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p, fun w ↦ ⟨(hp w).1, fun i ↦ ((hp w).2 i).trans (hb i)⟩⟩

theorem Gets.post {R : Ω → V → Prop} (h : Gets O b P)
    (hp : ∀ w v, P w v → R w v) : Gets O b R := by
  obtain ⟨p,hp'⟩ := h
  exact ⟨p, fun w ↦ ⟨hp w _ (hp' w).1, (hp' w).2⟩⟩

theorem Gets.bind (h : Gets O b P)
    (next : ∀ v, Gets O d fun w y ↦ P w v → Q w y) : Gets O (b+d) Q := by
  obtain ⟨p,hp⟩ := h
  unfold Gets at next
  choose q hq using next
  refine ⟨p.bind q, fun w ↦ ⟨?_, fun i ↦ ?_⟩⟩
  · rw [Plan.run_bind]
    exact (hq _ w).1 (hp w).1
  · rw [Plan.count_bind, Nat.cast_add]
    exact add_le_add ((hp w).2 i) ((hq _ w).2 i)

theorem Gets.map (h : Gets O b P) (f : V → W)
    (hf : ∀ w v, P w v → Q w (f v)) : Gets O b Q := by
  rw [← add_zero b]
  exact h.bind fun v ↦ Gets.pure (f v) fun w ↦ hf w v

theorem Read.query (O : System Ω U) (i : Id) (z : U) :
    Read O (price i) (fun w ↦ O w i z) := by
  refine ⟨.ask i z .done, fun w ↦ ⟨rfl, ?_⟩⟩
  intro a
  by_cases ha : a = i <;> simp [Plan.count, price, ha]

theorem Read.const (O : System Ω U) (v : V) : Read O 0 (fun _ ↦ v) :=
  Gets.pure v fun _ ↦ rfl

theorem Read.map {f : Ω → V} (h : Read O b f) (g : V → W) :
    Read O b fun w ↦ g (f w) :=
  Gets.map h g fun _ _ he ↦ congrArg g he

theorem Read.combine {T : Type} {f : Ω → V} {g : Ω → W}
    (h : Read O b f) (k : Read O d g) (r : V → W → T) :
    Read O (b+d) fun w ↦ r (f w) (g w) :=
  Gets.bind h fun v ↦ Gets.map k (r v) fun _ _ ey ex ↦ congrArg₂ r ex ey

theorem Read.sum [AddCommMonoid V] (S : Finset Id) (π : Id → Bill) (f : Ω → Id → V)
    (h : ∀ i, Read O (π i) (fun w ↦ f w i)) :
    Read O (∑ i ∈ S, π i) fun w ↦ ∑ i ∈ S, f w i := by
  induction S using Finset.induction_on with
  | empty => simpa using Read.const O (0 : V)
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).combine ih (· + ·)

/-- The state may include cached replies. All iterations share the same hidden instance. -/
theorem Gets.loop (s : V) (k : ℕ) (T : ℕ → Ω → V → V → Prop)
    (step : ∀ j < k, ∀ v, Gets O b (fun w u ↦ T j w v u)) :
    Gets O (scale k b) fun w v ↦ ∃ z : ℕ → V, z 0 = s ∧ z k = v ∧
      ∀ j < k, T j w (z j) (z (j+1)) := by
  induction k with
  | zero =>
    have h : scale 0 b = 0 := by ext; simp [scale]
    rw [Nat.cast_zero,h]
    exact Gets.pure s fun _ ↦ ⟨fun _ ↦ s,rfl,rfl,by simp⟩
  | succ k ih =>
    have h : scale (↑(k+1 : ℕ)) b = scale k b + b := by
      ext; simp [scale, add_mul]
    rw [h]
    apply (ih fun j hj ↦ step j (by omega)).bind
    intro v
    apply (step k (by omega) v).post
    rintro w u hu ⟨z,hz,hk,ht⟩
    refine ⟨fun j ↦ if j ≤ k then z j else u, by simp [hz], by simp, ?_⟩
    intro j hj
    by_cases h : j = k
    · subst j; simpa [hk] using hu
    · simpa [show j ≤ k by omega, show j+1 ≤ k by omega] using ht j (by omega)

end Saddle.Oracle
