/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechPhysical
import Baxter.XYZKoszulPivot

noncomputable section
namespace Baxter.XYZ.Cech

variable {J : Type} [Fintype J] [DecidableEq J]

def pivotAt (g : Face J) (S : J → Bool) (v : Top (spinDegree S)) : Prop :=
  ∀ a : SpinWords S, ¬KoszulTensor.isPivot (split g a.val).1 → spinCoordinates S v a = 0

omit [Fintype J] in
theorem insert_forget (f : Face J) (S : J → Bool) (a : SpinWords (addFace f S)) :
    withTriple f S (split f a.val).1 (forgetTriple f S a) = a := by
  apply Subtype.ext
  funext i
  have h10 : f 1 ≠ f 0 := f.injective.ne (by decide)
  have h20 : f 2 ≠ f 0 := f.injective.ne (by decide)
  have h21 : f 2 ≠ f 1 := f.injective.ne (by decide)
  by_cases h₀ : i = f 0
  · subst i; simp [withTriple,insertFace,split_apply]
  by_cases h₁ : i = f 1
  · subst i; simp [withTriple,insertFace,split_apply,h10]
  by_cases h₂ : i = f 2
  · subst i; simp [withTriple,insertFace,split_apply,h20,h21]
  simp [withTriple,forgetTriple,insertFace,h₀,h₁,h₂]

/-- Every target pair lifts through the geometric differential to a
representative supported on the two pivot spin words of the new face. -/
theorem faceKoszul_pivot_onto (z : ℂ) (f : Face J) (S : J → Bool) (hS : ∀ k, S (f k) = false)
    (B : Bool → Top (spinDegree S)) :
    ∃ v, faceKoszul z f S hS v = B ∧ pivotAt f (addFace f S) v := by
  let A (a : SpinWords (addFace f S)) :=
    KoszulTensor.liftRows (fun p => spinCoordinates S (B p) (forgetTriple f S a)) (split f a.val).1
  refine ⟨(spinCoordinates _).symm A,?_,?_⟩
  · funext p
    apply (spinCoordinates S).injective
    funext b
    rw [faceKoszul_coordinates]
    have h (j : Triple) : A (withTriple f S j b) =
        KoszulTensor.liftRows (fun p => spinCoordinates S (B p) b) j := by
      unfold A
      rw [forget_insert f S hS]
      change KoszulTensor.liftRows _ ((split f (insertFace f j b.val)).1) = _
      rw [split_insertFace]
    simpa only [LinearEquiv.apply_symm_apply,h] using
      congrFun (KoszulTensor.contract_liftRows z (fun p => spinCoordinates S (B p) b)) p
  · intro a ha
    rw [LinearEquiv.apply_symm_apply]
    exact KoszulTensor.liftRows_outside _ ha

/-- A pivot-supported cohomology class at a doubled face is detected by
its two singleton removals, with all spectator spins retained. -/
theorem faceKoszul_pivot_detects (z : ℂ) (f : Face J) (S : J → Bool) (hS : ∀ k, S (f k) = false)
    (v : Top (spinDegree (addFace f S))) (hp : pivotAt f (addFace f S) v) (hz : faceKoszul z f S hS v = 0) :
    v = 0 := by
  apply (spinCoordinates _).injective
  funext a
  let b := forgetTriple f S a
  let A := fun j => spinCoordinates _ v (withTriple f S j b)
  have hA (j) (hn : ¬KoszulTensor.isPivot j) : A j = 0 := by
    apply hp
    simpa [withTriple,split_insertFace] using hn
  have hC : KoszulTensor.contract z ℂ A = 0 := by
    funext p
    rw [← faceKoszul_coordinates z f S hS v p b,hz]
    simp
  have hr := congrFun (KoszulTensor.recover_pivots z A hA) (split f a.val).1
  rw [hC] at hr
  have hzero (j : Triple) : KoszulTensor.liftRows (0 : Bool → ℂ) j = 0 := by simp [KoszulTensor.liftRows]
  rw [hzero] at hr
  simpa [A,b,insert_forget] using hr.symm

/-- Removal at a disjoint face preserves the pivot-word support at g. -/
theorem faceKoszul_preserves_pivots (z : ℂ) (f g : Face J) (hg : ∀ i j, g i ≠ f j)
    (S : J → Bool) (hS : ∀ j, S (f j) = false)
    (v : Top (spinDegree (addFace f S))) (hp : pivotAt g (addFace f S) v) (p : Bool) :
    pivotAt g S (faceKoszul z f S hS v p) := by
  intro a ha
  rw [faceKoszul_coordinates,KoszulTensor.contract_apply]
  apply Finset.sum_eq_zero
  intro j _
  have h : (split g (withTriple f S j a).val).1 = (split g a.val).1 := by
    simp [withTriple,split_apply,insertFace,hg]
  rw [hp _ (h ▸ ha),smul_zero]

end Baxter.XYZ.Cech
