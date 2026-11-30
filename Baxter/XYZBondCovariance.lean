/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZSpinAxes
import Baxter.XYZTensorMultiplication
import Baxter.XYZPhysicalBonds

noncomputable section
open Matrix
open scoped Classical
namespace Baxter.XYZ

variable {I : Type*} [Fintype I] [DecidableEq I]

private def axisAtPair (a b : I) (j : Fin 3) : I → Matrix Bool Bool ℂ :=
  fun i => if i=a ∨ i=b then spinAxis j else 1

private theorem pair_restriction (a b : I) (hab : a≠b) (j : Fin 3) (s t : Word I) :
    siteTensor (axisAtPair a b j) s t=
      if agreeOff a b s t then spinAxis j (s a) (t a)*spinAxis j (s b) (t b) else 0 := by
  classical
  change (∏ i,axisAtPair a b j i (s i) (t i))=_
  by_cases h : agreeOff a b s t
  · rw [if_pos h]
    have e : (∏ i ∈ ({a,b} : Finset I),axisAtPair a b j i (s i) (t i))=
        ∏ i,axisAtPair a b j i (s i) (t i) := by
      apply Finset.prod_subset (Finset.subset_univ _)
      intro i _ hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      simp [axisAtPair,hi,Matrix.one_apply,h i (fun he => hi (.inl he)) (fun he => hi (.inr he))]
    rw [← e]
    simp [hab,axisAtPair]
  · rw [if_neg h]
    unfold agreeOff at h
    push Not at h
    obtain ⟨i,hi,hj,he⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [axisAtPair,hi,hj,he])

theorem bondAt_axes (J : Fin 3 → ℂ) (a b : I) (h : a≠b) :
    bondAt (J 0) (J 1) (J 2) a b=∑ i,J i • siteTensor (axisAtPair a b i) := by
  classical
  ext s t
  simp only [Matrix.sum_apply,Matrix.smul_apply,pair_restriction a b h]
  by_cases hs : agreeOff a b s t <;> simp [bondAt,bond,hs,Fin.sum_univ_three,spinAxis,mul_assoc]

def spinRotation {π : Equiv.Perm (Fin 3)} (U : SpinAxisChange π) (I : Type*) [Fintype I] :=
  siteTensor (fun _ : I => U.matrix)

theorem spinRotation_unitary {π : Equiv.Perm (Fin 3)} (U : SpinAxisChange π) :
    (spinRotation U I)ᴴ*spinRotation U I=1 ∧ spinRotation U I*(spinRotation U I)ᴴ=1 := by
  simp only [spinRotation,tensor_conjTranspose,tensor_mul,U.left_unitary,U.right_unitary,siteTensor_one,and_self]

private theorem rotate_pair {π : Equiv.Perm (Fin 3)} (U : SpinAxisChange π) (a b : I) (hab : a≠b) (j) :
    (spinRotation U I*siteTensor (axisAtPair a b j))*(spinRotation U I)ᴴ=siteTensor (axisAtPair a b (π j)) := by
  classical
  let r (i : I) := if i=a ∨ i=b then U.sign j else 1
  have hr : ∏ i,r i=1 := by
    have h : (∏ i ∈ ({a,b} : Finset I),r i)=∏ i,r i :=
      Finset.prod_subset (Finset.subset_univ _) (by intro i _ hi; simpa [r,Finset.mem_insert] using
        (if_neg (show ¬(i=a ∨ i=b) by simpa using hi) : (if i=a ∨ i=b then U.sign j else 1)=1))
    rw [← h]
    simp [r,hab,U.sign_square]
  have each (i : I) : (U.matrix*axisAtPair a b j i)*U.matrixᴴ = r i • axisAtPair a b (π j) i := by
    by_cases h : i=a ∨ i=b
    · simp only [r,axisAtPair,h,if_true,U.transport,Matrix.smul_mul,Matrix.mul_assoc,U.right_unitary,mul_one]
    · simp [axisAtPair,r,h,U.right_unitary]
  simp only [spinRotation,tensor_conjTranspose,tensor_mul,each,tensor_scalar_factors,hr,one_smul]

/-- The full finite tensor-product unitary implements an axis permutation
on each physical bond of an arbitrary spin lattice. -/
theorem rotate_bond {π : Equiv.Perm (Fin 3)} (U : SpinAxisChange π) (J : Fin 3 → ℂ)
    (a b : I) (hab : a≠b) :
    (spinRotation U I*bondAt (J 0) (J 1) (J 2) a b)*(spinRotation U I)ᴴ=
      bondAt (J (π.symm 0)) (J (π.symm 1)) (J (π.symm 2)) a b := by
  change _ = bondAt ((J ∘ π.symm) 0) ((J ∘ π.symm) 1) ((J ∘ π.symm) 2) a b
  rw [bondAt_axes J a b hab,bondAt_axes (J ∘ π.symm) a b hab]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,rotate_pair U a b hab]
  simpa only [Function.comp_apply,π.symm_apply_apply] using
    (Equiv.sum_comp π (fun j => J (π.symm j) • siteTensor (axisAtPair a b j)))

theorem rotated_coherent {π : Equiv.Perm (Fin 3)} (U : SpinAxisChange π) (v : I → Spinor) :
    spinRotation U I *ᵥ productVector v=productVector (fun i => U.matrix *ᵥ v i) := by
  funext s
  simp only [Matrix.mulVec,dotProduct,spinRotation,siteTensor,Matrix.of_apply,productVector,← Finset.prod_mul_distrib,
    Fintype.prod_sum]

end Baxter.XYZ
