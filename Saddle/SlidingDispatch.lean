import Saddle.SlidingSample

/-!
# Routing the two sampled sources at a retained component

The one-off observations for deleted blocks are stored before the first
restart and are reused as linear shifts at every subsequent stage.
-/
noncomputable section
namespace Saddle.Stochastic.Sliding
open Saddle.Oracle Saddle.Holder MeasureTheory

variable {X Ω : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {F : ℕ → MeasurableSpace Ω} {k : ℕ}

/-- Only an inactive pair needs an initial observation. -/
def cached (a : Stream Ω X) : Option (Fin k) → Ω → X
  | none => fun ω ↦ a 0 ω 0
  | some _ => 0

theorem cached_eq {P : Component X} {G : Fin k → Component X} {j : Option (Fin k)}
    (hk : kept P G j) {a : Stream Ω X} (ha : Observed μ F a P.g P.data.V) :
    cached a j =ᵐ[μ] fun _ ↦ offset P j := by
  cases j with
  | some i => exact Filter.EventuallyEq.rfl
  | none =>
    have h := (ha 0 0 aestronglyMeasurable_zero).2.2
    rw [(inactive P hk).2.2] at h
    filter_upwards [noise_zero h] with ω hω
    exact sub_eq_zero.mp hω

variable [CompleteSpace X]
private theorem exact_noise {e : Ω → X} {m : MeasurableSpace Ω}
    (h : e =ᵐ[μ] 0) : Noisy.Noise (mΩ := mΩ) μ m e 0 := by
  let : MeasurableSpace Ω := mΩ
  refine ⟨MemLp.zero.ae_eq h.symm, ?_, ?_⟩
  · exact (condExp_congr_ae (m := m) h).trans (by rw [condExp_zero])
  · apply le_of_eq
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h] with ω hω
    simp [hω]

private theorem observed_shift {a b : Ω → X} {u v : X} (hF : Monotone F)
    (ha : a =ᵐ[μ] fun _ ↦ u) (hb : b =ᵐ[μ] fun _ ↦ v) :
    Observed μ F (fun _ ω x ↦ x + a ω + b ω) (fun x ↦ x + u + v) 0 := by
  intro n x hx
  have hm := (hx.add (aestronglyMeasurable_const (b := u))).add
    (aestronglyMeasurable_const (b := v))
  have he : (fun ω ↦ x ω + u + v) =ᵐ[μ] fun ω ↦ x ω + a ω + b ω := by
    filter_upwards [ha, hb] with ω ha' hb'
    rw [ha', hb']
  refine ⟨hm, (hm.mono (hF (Nat.le_succ n))).congr he, exact_noise ?_⟩
  filter_upwards [he] with ω hω
  exact sub_eq_zero.mpr hω.symm

def route {P Q K : Component X} (L : Packing P Q K)
    (a b : Stream Ω X) (i : Fin L.n) : Stream Ω X :=
  if some i = L.x then a else if some i = L.y then b
  else fun _ ω x ↦ x + cached a L.x ω + cached b L.y ω

theorem route_observed {P Q K : Component X} (L : Packing P Q K)
    {a b : Stream Ω X} (hF : Monotone F)
    (ha : Observed μ F a P.g P.data.V) (hb : Observed μ F b Q.g Q.data.V)
    (hg : K.g = id) (hv : K.data.V = 0) (i : Fin L.n) :
    Observed μ F (route L a b i) (L.parts i).g (L.parts i).data.V := by
  unfold route
  split
  next h =>
    have hx := L.fst
    rw [← h] at hx
    change L.parts i = P at hx
    rw [hx]
    exact ha
  split
  next h =>
    have hy := L.snd
    rw [← h] at hy
    change L.parts i = Q at hy
    rw [hy]
    exact hb
  next hx hy =>
    have e := ((L.cover i).resolve_left hx).resolve_left hy
    have hh : (L.parts L.g).g = fun u ↦ u + offset P L.x + offset Q L.y := by
      funext u
      rw [L.gReply, hg, id_eq]
    rw [e, hh, L.gData, hv]
    exact observed_shift hF (cached_eq L.fst ha) (cached_eq L.snd hb)

end Saddle.Stochastic.Sliding
