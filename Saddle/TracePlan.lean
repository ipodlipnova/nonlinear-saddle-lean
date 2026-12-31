import Saddle.Terms

noncomputable section
namespace Saddle.Oracle.Trace
open Saddle.Energy Saddle.Budgets
variable {U Ω S T V W : Type} [TopologicalSpace U] [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace V] [TopologicalSpace W]
variable {O : System Ω U} {K D R : Bill} {P Q M N c s t : ℝ} {a b : Bool} {d : ℕ}

/-- The labels and the length are fixed. Every query and the final output
are continuous even on a tape of arbitrary, inconsistent replies. -/
inductive Regular {U V : Type} [TopologicalSpace U] [TopologicalSpace V] :
    {A : Type} → [TopologicalSpace A] → (A → Plan U V) → Prop
  | done {A} [TopologicalSpace A] (f : A → V) (hf : Continuous f) :
      Regular (fun s ↦ .done (f s))
  | ask {A} [TopologicalSpace A] (i : Id) (x : A → U) (k : A × U → Plan U V)
      (hx : Continuous x) (hk : Regular k) :
      Regular (fun s ↦ .ask i (x s) (fun u ↦ k (s,u)))

theorem Regular.pre {p : S → Plan U V} (hp : Regular p) {f : T → S} (hf : Continuous f) :
    Regular (fun t ↦ p (f t)) := by
  induction hp generalizing T with
  | done g hg => exact .done _ (hg.comp hf)
  | ask i x k hx _ ih =>
    exact .ask i _ (fun z ↦ k (f z.1,z.2)) (hx.comp hf)
      (ih (f := fun z : T × U ↦ (f z.1,z.2)) (by fun_prop))

theorem Regular.bind {p : S → Plan U V} (hp : Regular p) {q : S × V → Plan U W}
    (hq : Regular q) : Regular (fun s ↦ (p s).bind fun v ↦ q (s,v)) := by
  induction hp with
  | @done A _ g hg => exact hq.pre (f := fun s : A ↦ (s,g s)) (by fun_prop)
  | @ask A _ i x k hx _ ih =>
    exact .ask i x (fun z ↦ (k z).bind fun v ↦ q (z.1,v)) hx
      (ih (q := fun z ↦ q (z.1.1,z.2))
        (hq.pre (f := fun z : (A × U) × V ↦ (z.1.1,z.2)) (by fun_prop)))

def Gets (O : System Ω U) (b : Bill) (P : S → Ω → V → Prop) : Prop :=
  ∃ p : S → Plan U V, Regular p ∧ ∀ s w,
    P s w ((p s).run (O w)) ∧ ∀ i, ((p s).count (O w) i : ℝ) ≤ b i

def Read (O : System Ω U) (b : Bill) (f : S → Ω → V) : Prop :=
  Gets O b fun s w v ↦ v = f s w

section
variable {b d : Bill} {P : S → Ω → V → Prop} {Q : S → Ω → W → Prop}
theorem Gets.pure (v : S → V) (hv : Continuous v) (h : ∀ s w, P s w (v s)) :
    Gets O 0 P := by
  exact ⟨_, .done v hv, fun s w ↦ ⟨h s w, by simp [Plan.count]⟩⟩

theorem Gets.pre (h : Gets O b P) {f : T → S} (hf : Continuous f) :
    Gets O b (fun t ↦ P (f t)) := by
  obtain ⟨p,hp,e⟩ := h
  exact ⟨_,hp.pre hf,fun t ↦ e (f t)⟩

theorem Gets.weaken (h : Gets O b P) (hb : b ≤ d) : Gets O d P := by
  obtain ⟨p,r,hp⟩ := h
  exact ⟨p,r,fun s w ↦ ⟨(hp s w).1,fun i ↦ ((hp s w).2 i).trans (hb i)⟩⟩

theorem Gets.post {R : S → Ω → V → Prop} (h : Gets O b P)
    (hp : ∀ s w v, P s w v → R s w v) : Gets O b R := by
  obtain ⟨p,r,e⟩ := h
  exact ⟨p,r,fun s w ↦ ⟨hp s w _ (e s w).1,(e s w).2⟩⟩

theorem Gets.bind (h : Gets O b P)
    (next : Gets O d fun x : S × V ↦ fun w y ↦ P x.1 w x.2 → Q x.1 w y) :
    Gets O (b+d) Q := by
  obtain ⟨p,r,hp⟩ := h
  obtain ⟨q,t,hq⟩ := next
  refine ⟨_, r.bind t, fun s w ↦ ⟨?_, fun i ↦ ?_⟩⟩
  · rw [Plan.run_bind]
    exact (hq (s,(p s).run (O w)) w).1 (hp s w).1
  · rw [Plan.count_bind,Nat.cast_add]
    exact add_le_add ((hp s w).2 i) ((hq (s,(p s).run (O w)) w).2 i)

theorem Gets.map (h : Gets O b P) (g : S × V → W) (hg : Continuous g)
    (hf : ∀ s w v, P s w v → Q s w (g (s,v))) : Gets O b Q := by
  rw [← add_zero b]
  exact h.bind (Gets.pure g hg fun a w ↦ hf _ w _)

theorem Read.query (O : System Ω U) (i : Id) {z : S → U} (hz : Continuous z) :
    Read O (price i) (fun s w ↦ O w i (z s)) := by
  refine ⟨_, .ask i z (fun a ↦ .done a.2) hz (.done _ continuous_snd),
    fun _ _ ↦ ⟨rfl, ?_⟩⟩
  intro a
  by_cases ha : a = i <;> simp [Plan.count,price,ha]

theorem Read.free (O : System Ω U) {v : S → V} (hv : Continuous v) :
    Read O 0 (fun s _ ↦ v s) := Gets.pure v hv fun _ _ ↦ rfl

theorem Read.pre {f : S → Ω → V} (h : Read O b f) {u : T → S} (hu : Continuous u) :
    Read O b (fun t ↦ f (u t)) := Gets.pre h hu

theorem Read.map {f : S → Ω → V} (h : Read O b f) (g : S × V → W) (hg : Continuous g) :
    Read O b fun s w ↦ g (s,f s w) :=
  Gets.map h g hg fun _ _ _ he ↦ by rw [he]

theorem Read.combine {f : S → Ω → V} {g : S → Ω → W}
    (h : Read O b f) (k : Read O d g) (r : V → W → T)
    (hr : Continuous (Function.uncurry r)) :
    Read O (b+d) fun s w ↦ r (f s w) (g s w) :=
  Gets.bind h (Gets.map (k.pre (continuous_fst (Y := V))) (fun x ↦ r x.1.2 x.2)
    (hr.comp (continuous_fst.snd.prodMk continuous_snd))
    fun _ _ _ ey ex ↦ congrArg₂ r ex ey)

theorem Read.sum [AddCommMonoid V] [ContinuousAdd V] (I : Finset Id) (π : Id → Bill)
    (f : S → Ω → Id → V) (h : ∀ i, Read O (π i) (fun s w ↦ f s w i)) :
    Read O (∑ i ∈ I, π i) fun s w ↦ ∑ i ∈ I, f s w i := by
  induction I using Finset.induction_on with
  | empty => simpa using Read.free O (v := fun _ : S ↦ (0:V)) continuous_const
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).combine ih (· + ·) (continuous_fst.add continuous_snd)

theorem Gets.loop {s : S → V} (hs : Continuous s) (k : ℕ) (T : ℕ → S → Ω → V → V → Prop)
    (step : ∀ j < k, Gets O b (fun x : S × V ↦ fun w u ↦ T j x.1 w x.2 u)) :
    Gets O (scale k b) fun a w v ↦ ∃ z : ℕ → V, z 0 = s a ∧ z k = v ∧
      ∀ j < k, T j a w (z j) (z (j+1)) := by
  induction k with
  | zero =>
    have h : scale 0 b = 0 := by ext; simp [scale]
    rw [Nat.cast_zero,h]
    exact Gets.pure s hs fun a _ ↦ ⟨fun _ ↦ s a,rfl,rfl,by simp⟩
  | succ k ih =>
    have h : scale (↑(k+1 : ℕ)) b = scale k b + b := by
      ext; simp [scale, add_mul]
    rw [h]
    apply (ih fun j hj ↦ step j (by omega)).bind
    apply (step k (by omega)).post
    rintro ⟨a,v⟩ w u hu ⟨z,hz,hk,ht⟩
    refine ⟨fun j ↦ if j ≤ k then z j else u, by simp [hz], by simp, ?_⟩
    intro j hj
    by_cases h : j = k
    · subst j; simpa [hk] using hu
    · simpa [show j ≤ k by omega, show j+1 ≤ k by omega] using ht j (by omega)
end

end Saddle.Oracle.Trace

