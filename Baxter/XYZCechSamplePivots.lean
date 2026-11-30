/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechTopComparison
import Baxter.XYZCechPivot

noncomputable section
namespace Baxter.XYZ.Cech

variable {n x y : ℕ}

def gapBits (k : LaurentIndex n) (i : Fin n) := decide (k i = -2)

/-- Pivot support can be tested directly on a Laurent sample, independently
of the identification of its twist with a spin-degree vector. -/
def samplePivot (g : Face (Fin n)) (d : LaurentIndex n) (a : Laurent (Fin n)) : Prop :=
  ∀ k ∈ gap d, ¬KoszulTensor.isPivot (split g (gapBits k)).1 → a k = 0

private theorem gapBits_exponent (v : Fin n → Bool) : gapBits (exponent v) = v := by
  funext i
  cases hv : v i <;> simp [gapBits,exponent,hv]

theorem samplePivot_iff (g : Face (Fin n)) (S : Fin n → Bool) (a : Laurent (Fin n)) :
    samplePivot g (spinDegree S) a ↔ pivotAt g S (Submodule.Quotient.mk a) := by
  constructor
  · intro h b hb
    rw [spinCoordinates_mk]
    exact h _ (wordEquiv S b).property (by simpa [gapBits_exponent] using hb)
  · intro h k hk hn
    obtain ⟨b,hb⟩ := (wordEquiv S).surjective ⟨k,hk⟩
    have he : exponent b.val = k := congrArg Subtype.val hb
    subst k
    simpa [spinCoordinates_mk] using h b (by simpa [gapBits_exponent] using hn)

theorem sampled_pair_preimage (e : Fin n ≃ Edge x y) (u : Cell x y × Bool) (z : ℂ)
    (S : Fin n → Bool) (hS : ∀ j, S (numberedFace e u j) = false)
    (d d' : LaurentIndex n) (width : d' = addPowers d (rowWidth e u))
    (high : d' = spinDegree S) (t : Bool → Top d') :
    ∃ b : laurentCycles d n,
      (∀ p, topSample _ (rowBetween e z u p d d' width b.val) = t p) ∧
      samplePivot (numberedFace e u) d (sample d (List.replicate n none) b.val) := by
  revert width t
  subst d'
  intro width t
  have hw := width.symm.trans (doubled_face_width e u S hS)
  have he : d = spinDegree (addFace (numberedFace e u) S) := funext (fun i => add_right_cancel (congrFun hw i))
  subst d
  let T (p : Bool) := if p then t false else -t true
  obtain ⟨b,hb,hp⟩ := faceKoszul_pivot_onto z (numberedFace e u) S hS T
  obtain ⟨c,hc⟩ := topSample_onto_cycles _ b
  refine ⟨c,?_,(samplePivot_iff ..).mpr ?_⟩
  · have H (p) := (topSample_face e u S hS z c.val p).symm.trans (by simpa [hc] using congrFun hb p)
    intro p
    cases p
    · exact H true
    · simpa [T] using congrArg Neg.neg (H false)
  · change pivotAt _ _ (topSample _ c.val)
    simpa [hc] using hp

/-- Multiplication by the physical row at a doubled face `u` preserves the
two-pivot support of the full-overlap sample at any face `g` disjoint from `u`. -/
theorem sampled_row_preserves_pivots (e : Fin n ≃ Edge x y) (u : Cell x y × Bool) (g : Face (Fin n)) (z : ℂ)
    (disj : ∀ i j, g i ≠ numberedFace e u j) (p : Bool)
    (S : Fin n → Bool) (hS : ∀ j, S (numberedFace e u j) = false)
    (d d' : LaurentIndex n) (width : d' = addPowers d (rowWidth e u))
    (high : d' = spinDegree S) (v : (laurentColumn d).space)
    (h : samplePivot g d (sample d (List.replicate n none) v)) :
    samplePivot g d' (sample d' (List.replicate n none) (rowBetween e z u p d d' width v)) := by
  revert width
  subst d'
  intro width
  have hw := width.symm.trans (doubled_face_width e u S hS)
  have he : d = spinDegree (addFace (numberedFace e u) S) := funext (fun i => add_right_cancel (congrFun hw i))
  subst d
  have hh := (samplePivot_iff ..).mp h
  change pivotAt g _ (topSample _ v) at hh
  apply (samplePivot_iff ..).mpr
  intro b hb
  cases p
  · have H := faceKoszul_preserves_pivots z (numberedFace e u) g disj S hS _ hh true b hb
    rwa [topSample_face] at H
  · have H := faceKoszul_preserves_pivots z (numberedFace e u) g disj S hS _ hh false b hb
    rw [topSample_face] at H
    simpa [topSample] using H

end Baxter.XYZ.Cech
