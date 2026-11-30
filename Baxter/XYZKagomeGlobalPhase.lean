/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCompletion
import Baxter.XYZKagomeJacobian
import Baxter.XYZMatchingGeometry

noncomputable section
namespace Baxter.XYZ

abbrev SpinRay := Option ℂ

def spinRay (a : Spinor) : SpinRay := if a false=0 then none else some (a true / a false)

def sectionRay : SpinRay → Spinor
  | none => fun p => if p then 1 else 0
  | some t => slope t

def rayScale (a : Spinor) := if a false=0 then a true else a false

theorem spinRay_section (t : SpinRay) : spinRay (sectionRay t) = t := by
  cases t <;> simp [spinRay,sectionRay,slope]

theorem sectionRay_ne_zero (t : SpinRay) : sectionRay t ≠ 0 := by
  cases t with
  | none => intro h; simpa [sectionRay] using congrFun h true
  | some t => intro h; simpa [sectionRay,slope] using congrFun h false

theorem rayScale_ne_zero {a : Spinor} (ha : a ≠ 0) : rayScale a ≠ 0 := by
  by_cases hf : a false = 0
  · have ht : a true ≠ 0 := fun h => ha (funext (fun p => by cases p <;> assumption))
    simpa [rayScale,hf] using ht
  · simp [rayScale,hf]

theorem rescale_sectionRay (a : Spinor) : rayScale a • sectionRay (spinRay a) = a := by
  funext b
  by_cases h : a false = 0 <;> cases b <;> simp [rayScale,sectionRay,spinRay,h,slope]
  field_simp

theorem spinRay_eq_iff (a b : Spinor) (ha : a ≠ 0) (hb : b ≠ 0) :
    spinRay a = spinRay b ↔ spinorDet a b = 0 := by
  have hn (t : Spinor) (h : t ≠ 0) : t false = 0 → t true ≠ 0 :=
    fun hf ht => h (funext (fun p => by cases p <;> assumption))
  by_cases af : a false=0 <;> by_cases bf : b false=0
  · simp [spinRay,spinorDet,af,bf]
  · simp [spinRay,spinorDet,af,bf,hn a ha af]
  · simp [spinRay,spinorDet,af,bf,hn b hb bf]
  · simp [spinRay,spinorDet,af,bf,div_eq_div_iff af bf,sub_eq_zero]
    rw [mul_comm (b true) (a false),eq_comm]

/-- The pinned quadratic determines the unordered pair as a multiset
including repeated roots. -/
theorem phase_unordered_completion (z : ℂ) (hz : z^2 ≠ 1) (a b c b' c' : Spinor)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hb' : b' ≠ 0) (hc' : c' ≠ 0)
    (h : Phase z a b c) (h' : Phase z a b' c') :
    ({spinRay b,spinRay c} : Multiset SpinRay) = {spinRay b',spinRay c'} := by
  have he (r : SpinRay) :
      (spinRay b = r ∨ spinRay c = r) ↔ (spinRay b'=r ∨ spinRay c'=r) := by
    have H (t : Spinor) (ht : t ≠ 0) : spinorDet t (sectionRay r) = 0 ↔ spinRay t = r := by
      rw [← spinRay_eq_iff t _ ht (sectionRay_ne_zero r),spinRay_section]
    simpa only [H _ hb,H _ hc,H _ hb',H _ hc'] using
      phase_completion_roots z hz a b c b' c' ha hb hc hb' hc' h h' (sectionRay r)
  have h₁ := he (spinRay b)
  have h₂ := he (spinRay c)
  have h₃ := he (spinRay b')
  have h₄ := he (spinRay c')
  rcases (show (spinRay b = spinRay b' ∧ spinRay c = spinRay c') ∨
      (spinRay b = spinRay c' ∧ spinRay c = spinRay b') by grind) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [h₁,h₂]
  · rw [h₁,h₂,Multiset.pair_comm]

def unorderedThree {α : Type*} (a : Fin 3 → α) : Multiset α :=
  a 0 ::ₘ a 1 ::ₘ a 2 ::ₘ 0

private def rotateThree {α : Type*} (a : Fin 3 → α) (i : Fin 3) : Fin 3 → α :=
  ![a i,a (i+1),a (i+2)]

private theorem rotate_phase (z : ℂ) (a : Fin 3 → Spinor) (i : Fin 3)
    (h : Phase z (a 0) (a 1) (a 2)) :
    Phase z (rotateThree a i 0) (rotateThree a i 1) (rotateThree a i 2) := by
  obtain ⟨hf,hg⟩ := h
  fin_cases i
  · exact ⟨hf,hg⟩
  · change Phase z (a 1) (a 2) (a 0)
    exact ⟨by convert hf using 1; unfold F; ring, by convert hg using 1; unfold G; ring⟩
  · change Phase z (a 2) (a 0) (a 1)
    exact ⟨by convert hf using 1; unfold F; ring, by convert hg using 1; unfold G; ring⟩

private theorem rotate_unordered {α : Type*} (a : Fin 3 → α) (i : Fin 3) :
    unorderedThree (rotateThree a i) = unorderedThree a := by
  fin_cases i
  · rfl
  · change a 1 ::ₘ {a 2,a 0} = a 0 ::ₘ {a 1,a 2}
    exact (congrArg (Multiset.cons (a 1)) (Multiset.pair_comm (a 2) (a 0))).trans
      (Multiset.cons_swap (a 1) (a 0) {a 2})
  · change a 2 ::ₘ {a 0,a 1} = a 0 ::ₘ {a 1,a 2}
    exact (Multiset.cons_swap (a 2) (a 0) {a 1}).trans
      (congrArg (Multiset.cons (a 0)) (Multiset.pair_comm (a 2) (a 1)))

private theorem common_three (z : ℂ) (hz : z^2 ≠ 1) (a b : Fin 3 → Spinor)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hA : Phase z (a 0) (a 1) (a 2)) (hB : Phase z (b 0) (b 1) (b 2))
    (i : Fin 3) (hi : a i = b i) :
    unorderedThree (spinRay ∘ a) = unorderedThree (spinRay ∘ b) := by
  have h₁ := rotate_phase z a i hA
  have h₂ := rotate_phase z b i hB
  change Phase z (a i) (a (i+1)) (a (i+2)) at h₁
  change Phase z (b i) (b (i+1)) (b (i+2)) at h₂
  rw [← hi] at h₂
  have he := phase_unordered_completion z hz _ _ _ _ _ (ha i) (ha _) (ha _) (hb _) (hb _) h₁ h₂
  rw [← rotate_unordered (spinRay ∘ a) i,← rotate_unordered (spinRay ∘ b) i]
  change spinRay (a i) ::ₘ {spinRay (a (i+1)),spinRay (a (i+2))} =
    spinRay (b i) ::ₘ {spinRay (b (i+1)),spinRay (b (i+2))}
  rw [hi,he]

/-- Every face of a physical product solution carries the same unordered
triple of projective rays, with multiplicity. -/
theorem kagome_global_unordered {x y : ℕ} [NeZero x] [NeZero y] (z : ℂ) (hz : z^2 ≠ 1)
    (a : Edge x y → Spinor) (ha : ∀ e, a e ≠ 0)
    (h : ∀ v : Cell x y × Bool, Phase z (a (honeycombFace v 0)) (a (honeycombFace v 1))
      (a (honeycombFace v 2))) (v : Cell x y × Bool) :
    unorderedThree (spinRay ∘ a ∘ honeycombFace v) =
      unorderedThree (spinRay ∘ a ∘ honeycombFace ((0,0),true)) := by
  let B (v : Cell x y × Bool) := unorderedThree (spinRay ∘ a ∘ honeycombFace v)
  have he (u : Cell x y) (d : Fin 3) : B (u,false) = B (whiteEnd (u,d),true) := by
    apply common_three z hz _ _ (fun i => ha _) (fun i => ha _) (h _) (h _) d
    change a (u,d) = a (honeycombFace (whiteEnd (u,d),true) d)
    rw [Honeycomb.black_inverse (u,d)]
  have hw := white_assignment_constant_of_neighbours (fun u => B (u,true))
    (fun u => ⟨(he u 0).symm.trans (he u 1),(he u 1).symm.trans (he u 2)⟩)
  rcases v with ⟨u, _ | _⟩
  · exact (he u 0).trans (hw _)
  · exact hw u

end Baxter.XYZ
