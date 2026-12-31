import Saddle.Stabilizer

noncomputable section
namespace Saddle.Hard.Rotation
open Real MeasureTheory Topology Filter
open scoped ENNReal RealInnerProductSpace
variable {n m k d : ℕ} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
variable {s t : GroupR m n → GroupR m n → Prop}
variable {a : GroupR m n → Bundle m n}

def equivariant (s : GroupR m n → GroupR m n → Prop)
    (a : GroupR m n → Bundle m n) := ∀ x g, s x g → a (g*x) = move g (a x)

theorem Ready.previous (hs : Ready s) (x : GroupR m n) (r : GroupR m n) (hr : s x r)
    (b : Bundle m n) : s x (adjust b r) := by
  obtain ⟨A,hA⟩ := hs.fixed x
  rw [hA] at hr ⊢
  intro i w hw
  change (mirror (r i (b i)-b i)*r i) w = _
  rw [app_mul,hr i w hw,mirror_fixed _ _ _ (hr i w hw)]

def improved (hs : Ready s) (P : Kernel s)
    (ha : Measurable a) (hk : Known (add s a) a) : Kernel (add s a) where
  r x :=
    { cut := fun g ↦ adjust (a x) ((P.r x).cut g)
      meas := adjust_meas measurable_const (P.r x).meas
      mem := fun g ↦ ⟨hs.previous x _ ((P.r x).mem g) _,adjust_ok _ _⟩
      left := fun g hg u ↦ by rw [(P.r x).left g hg.1,adjust_left hg.2]
      right := fun g hg u ↦ by rw [(P.r x).right g hg.1,adjust_right hg.2] }
  meas := adjust_meas (ha.comp measurable_fst) P.meas
  fixed := by
    intro h x g hg
    change adjust (a (g*x)) _ = adjust (a x) _
    rw [hk _ _ hg,show (P.r (g*x)).cut h = _ from P.fixed h x g hg.1]

theorem Ready.attach (hs : Ready s) (ha : Measurable a)
    (caseA : Known s a ∨ equivariant s a) : Ready (add s a) := by
  obtain ⟨P⟩ := hs.proj
  have hk : Known (add s a) a := by
    intro x g hg
    exact caseA.elim (fun h ↦ h x g hg.1) (fun h ↦ (h x g hg.1).trans hg.2)
  let Q := improved hs P ha hk
  refine ⟨?_,⟨Q⟩,?_,?_⟩
  · rcases caseA with h|h
    · apply preserve_backward P hs.inv Q.r (fun _ _ hg ↦ hg.1)
      intro x g hg u;unfold add;rw [hs.same x g hg,h x g hg]
    · apply preserve_forward P hs.inv Q.r (fun _ _ hg ↦ hg.1)
      intro x g hg u;unfold add;rw [hs.same x g hg,h x g hg]
      have he : s x u ↔ s x (g⁻¹*u*g) := by
        obtain ⟨A,hA⟩ := hs.fixed x
        rw [hA] at hg ⊢
        constructor
        · intro hu i w hw
          change (g i)⁻¹ (u i (g i w)) = w
          rw [hg i w hw,hu i w hw]
          exact (congrArg (fun z ↦ (g i)⁻¹ z) (hg i w hw).symm).trans (invapp _ _)
        · intro hu i w hw
          have h' : (g i)⁻¹ (u i (g i w)) = w := hu i w hw
          have hh := congrArg (g i) h'
          rw [appinv,hg i w hw] at hh
          exact hh
      rw [← he,move_mul,move_mul]
      have hin : Function.Injective (move g⁻¹) :=
        Function.LeftInverse.injective (g:=move g) (fun z ↦ by rw [← move_mul,mul_inv_cancel,move_one])
      rw [← hin.eq_iff (a:=move u (move g (a x))) (b:=move g (a x)),move_inv]
  · intro x g hg
    funext u;unfold add;rw [hs.same x g hg.1,hk x g hg]
  · intro x
    obtain ⟨A,hA⟩ := hs.fixed x
    refine ⟨fun i ↦ insert (a x i) (A i),?_⟩
    funext g;apply propext
    unfold add;rw [hA];constructor
    · rintro ⟨hh,h'⟩ i w (rfl|hw)
      · exact congrFun h' i
      · exact hh i w hw
    · intro h
      exact ⟨fun i w hw ↦ h i w (Or.inr hw),funext fun i ↦ h i _ (Or.inl rfl)⟩

end Saddle.Hard.Rotation
