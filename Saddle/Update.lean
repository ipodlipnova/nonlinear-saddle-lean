import Saddle.Allocation

/-! The cache invariant and the construction of the actual outer update. -/
noncomputable section
namespace Saddle.Oracle

open Saddle.Energy Saddle.Budgets Saddle.Bridge
variable {Ω U X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {O : System Ω U} {K D R : Bill} {P Q M N c A B n : ℝ} {a b e f : Bool}

abbrev Store (X Y : Type) := State X Y × X

def mix0 (A i : ℝ) (x : X) := (1-i/A) • x
def mixAt (A i : ℝ) (x y : X) := mix0 A i x + (i/A) • y

theorem mixAt_ok (hA : 0 < A) (i : ℝ) (x y : X) : Mix A i (mixAt A i x y) x y := by
  unfold mixAt mix0 Mix
  rw [smul_add, smul_smul, smul_smul, show A*(1-i/A) = A-i by field_simp,
    show A*(i/A) = i by field_simp]

theorem explicit_small (ha : Valid a P K) (hn : 1 ≤ n) (h : remains a n P = false) :
    P ≤ 64*n^2/64 := by
  cases a
  · rw [(ha rfl).1]; positivity
  · simp [remains] at h
    linarith

def advance (B A i : ℝ) (s : Store X Y) (z : Pair X Y) (cache r : X) (d : Y) :
    Store X Y :=
  (⟨z.fst, mixAt A i s.1.b z.fst, z.snd, s.1.u - B⁻¹ • r,
    s.1.v - (2*B)⁻¹ • (i • d)⟩, cache)

namespace Link
variable (G : Link O X Y M N c R) (p : Term O X P K) (q : Term O Y Q D)

def Correct (B A i : ℝ) (w : Ω) (s t : Store X Y) : Prop :=
  t.2 = t.1.x + G.dx w t.1.x t.1.y ∧
  ((A-i) • s.2 = (A-i) • (s.1.x + G.dx w s.1.x s.1.y) →
    ∀ x (hx : G.field p q w x = 0), ∃ h ξ η r d,
      Step (G.problem p q w x hx) B A i s.1 t.1 h ξ η r d)

theorem advance_ok (hA : 0 < A) (hB : 0 < B) (i : ℝ) (s : Store X Y)
    (hp : e = false → P ≤ B/64) (hq : f = false → Q ≤ B/64)
    (w : Ω) (z : Pair X Y) (g : X) (l : Y)
    (hg : g = gate (!e) ((p.fn w).grad (mixAt A i s.1.b s.1.u)))
    (hl : l = gate (!f) ((q.fn w).grad (mixAt A i s.1.y s.1.v)))
    (he : Energy.Residual B A (G.residualX p w A i e (mix0 A i s.1.b) s.2 g z)
      (z.fst-s.1.u) (G.residualY q w f l z) (z.snd-mixAt A i s.1.y s.1.v)) :
    G.Correct p q B A i w s
      (advance B A i s z (z.fst + G.dx w z.fst z.snd)
        (G.residualX p w A i e (mix0 A i s.1.b) s.2 g z) (G.residualY q w f l z)) := by
  refine ⟨rfl, ?_⟩
  intro hc x hx
  let h := mixAt A i s.1.y s.1.v
  let ξ := if e then mixAt A i s.1.b z.fst else mixAt A i s.1.b s.1.u
  let η := if f then z.snd else h
  refine ⟨h, ξ, η, _, _, mixAt_ok hA i _ _, mixAt_ok hA i _ _, ?_, ?_, ?_, ?_, ?_, ?_, he⟩
  · by_cases h' : e = true
    · exact Or.inl (by simp [ξ, h', advance])
    · right
      rw [show ξ = mixAt A i s.1.b s.1.u by simp [ξ,h']]
      refine ⟨mixAt_ok hA i _ _, ?_⟩
      change (p.fn w).L ≤ _
      rw [p.level]
      exact hp (by simpa using h')
  · by_cases h' : f = true
    · exact Or.inl (by simp [η, h', advance])
    · right
      refine ⟨by simp [η,h'], ?_⟩
      change (q.fn w).L ≤ _
      rw [q.level]
      exact hq (by simpa using h')
  · change G.residualX p w A i e (mix0 A i s.1.b) s.2 g z =
      A • (z.fst + G.dx w z.fst z.snd) - (A-i) • (s.1.x + G.dx w s.1.x s.1.y) +
        i • (p.fn w).grad ξ
    unfold residualX
    rw [hc, hg]
    cases e <;> simp [gate,ξ,mixAt]
  · change G.residualY q w f l z = z.snd - -G.dy w z.fst z.snd + (q.fn w).grad η
    rw [sub_neg_eq_add, residualY, hl]
    cases f <;> simp [gate,η,h]
  · simp only [advance, sub_sub_cancel, smul_inv_smul₀ hB.ne']
  · simp only [advance, sub_sub_cancel, smul_inv_smul₀ (show 2*B ≠ 0 by positivity)]

theorem finish_step (hA : 0 < A) (hB : 0 < B) (i : ℝ) (s : Store X Y)
    (hp : e = false → P ≤ B/64) (hq : f = false → Q ≤ B/64)
    (v : Pair X Y) (g : X) (l : Y) :
    let h := mixAt A i s.1.y s.1.v
    Gets O (post e f K D R) fun w t ↦
      ‖G.transformed p q A B i e f (mix0 A i s.1.b) w v +
        pair (shiftX A B i s.1.u s.2 g) (shiftY B h l)‖ ≤ 1/16 * ‖v-encode A B s.1.u h‖ →
      pair g l = pair (gate (!e) ((p.fn w).grad (mixAt A i s.1.b s.1.u)))
        (gate (!f) ((q.fn w).grad h)) → G.Correct p q B A i w s t := by
  intro h
  let z := trial A B v
  have ha := ((p.fetch e (mixAt A i s.1.b z.fst)).combine (q.fetch f z.snd) pair).combine
    (G.read z.fst z.snd) (fun u v ↦ (u,v))
  apply Gets.map ha (fun out ↦
    let cache := z.fst + out.2.fst
    let r := A • cache - (A-i) • s.2 + i • (g + out.1.fst)
    let d := z.snd + out.2.snd + (l + out.1.snd)
    advance B A i s z cache r d)
  intro w out hout hv hg
  subst out
  rw [identify G p q hA hB] at hv
  exact G.advance_ok p q hA hB i s hp hq w z g l
    (congrArg (fun z : Pair X Y ↦ z.fst) hg) (congrArg (fun z : Pair X Y ↦ z.snd) hg)
    (weighted hA hB hv)

end Link
end Saddle.Oracle
