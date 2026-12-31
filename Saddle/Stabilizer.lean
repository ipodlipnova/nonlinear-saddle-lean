import Saddle.Mirror

noncomputable section
namespace Saddle.Hard.Rotation
open Real MeasureTheory Topology Filter
open scoped ENNReal RealInnerProductSpace
variable {n m k d : ℕ} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

abbrev GroupR (m n : ℕ) := Fin m → Rot n
abbrev Bundle (m n : ℕ) := Fin m → V n
def move (g : GroupR m n) (p : Bundle m n) : Bundle m n := fun i ↦ g i (p i)

theorem move_mul (g r : GroupR m n) (p : Bundle m n) :
    move (g*r) p = move g (move r p) := rfl
theorem move_one (p : Bundle m n) : move 1 p = p := rfl
theorem move_inv (g : GroupR m n) (p : Bundle m n) : move g⁻¹ (move g p) = p := by
  rw [← move_mul,inv_mul_cancel,move_one]
theorem move_meas {g : X → GroupR m n} {p : X → Bundle m n}
    (hg : Measurable g) (hp : Measurable p) : Measurable (fun x ↦ move (g x) (p x)) :=
  measurable_pi_lambda _ fun i ↦ act ((measurable_pi_apply i).comp hg) ((measurable_pi_apply i).comp hp)

def fixAll (A : Fin m → Set (V n)) (g : GroupR m n) :=
  ∀ i w, w ∈ A i → g i w = w
def add (s : GroupR m n → GroupR m n → Prop)
    (a : GroupR m n → Bundle m n) (x g : GroupR m n) := s x g ∧ move g (a x) = a x

structure Ready (s : GroupR m n → GroupR m n → Prop) : Prop where
  inv : Stable s
  proj : Nonempty (Kernel s)
  same : Known s s
  fixed : ∀ x, ∃ A, s x = fixAll A

theorem start : Ready (m:=m) (n:=n) (fun _ _ ↦ True) := by
  refine ⟨initial,⟨⟨fun _ ↦ ⟨id,measurable_id,fun _ ↦ trivial,fun _ _ _ ↦ rfl,fun _ _ _ ↦ rfl⟩,
    measurable_snd,fun _ _ _ _ ↦ rfl⟩⟩,fun _ _ _ ↦ rfl,?_⟩
  intro x;refine ⟨fun _ ↦ ∅,?_⟩
  funext g;simp [fixAll]

def adjust (a : Bundle m n) (r : GroupR m n) : GroupR m n :=
  fun i ↦ mirror (r i (a i)-a i)*r i

theorem adjust_meas {a : X → Bundle m n} {r : X → GroupR m n}
    (ha : Measurable a) (hr : Measurable r) :
    Measurable (fun x ↦ adjust (a x) (r x)) := by
  apply measurable_pi_lambda
  intro i
  have ha' := (measurable_pi_apply i).comp ha
  have hr' := (measurable_pi_apply i).comp hr
  exact (mirror_meas.comp ((act hr' ha').sub ha')).mul hr'

theorem adjust_ok (a : Bundle m n) (r : GroupR m n) : move (adjust a r) a = a :=
  by
    funext i
    change (mirror (r i (a i)-a i)*r i) (a i) = a i
    rw [app_mul,mirror_send ((r i).norm_map (a i))]

theorem adjust_left {g : GroupR m n} {a : Bundle m n}
    (h : move g a = a) (r : GroupR m n) : adjust a (g*r) = g*adjust a r := by
  funext i;apply LinearIsometryEquiv.ext;intro v
  have hi : g i (a i) = a i := congrFun h i
  change mirror (g i (r i (a i))-a i) (g i (r i v)) = g i (mirror (r i (a i)-a i) (r i v))
  rw [← mirror_cov, map_sub,hi]

theorem adjust_right {g : GroupR m n} {a : Bundle m n}
    (h : move g a = a) (r : GroupR m n) : adjust a (r*g) = adjust a r*g := by
  funext i;apply LinearIsometryEquiv.ext;intro v
  have hi : g i (a i) = a i := congrFun h i
  change mirror (r i (g i (a i))-a i) (r i (g i v)) = mirror (r i (a i)-a i) (r i (g i v))
  rw [hi]
end Saddle.Hard.Rotation
