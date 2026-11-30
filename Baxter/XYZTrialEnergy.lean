/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZTrialVectors
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

noncomputable section
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
namespace Baxter.XYZ

def faceBound (z : ℝ) : ℝ := ‖h z-e z • 1‖

theorem faceBound_nonneg (z : ℝ) : 0≤faceBound z := norm_nonneg _

private theorem face_upper (z : ℝ) : ((faceBound z : ℂ) • 1 - (h z-e z • 1)).PosSemidef := by
  letI : CStarAlgebra (Matrix Triple Triple ℂ) := {}
  have ha : IsSelfAdjoint (h z-e z • 1) := (physical_posSemidef z).isHermitian
  have hm : h z-e z • 1 ≤ algebraMap ℝ (Matrix Triple Triple ℂ) ‖h z-e z • 1‖ :=
    IsSelfAdjoint.le_algebraMap_norm_self (A:=Matrix Triple Triple ℂ) ha
  have H := Matrix.le_iff.mp hm
  have scalar : algebraMap ℝ (Matrix Triple Triple ℂ) (faceBound z) =
      (faceBound z : ℂ) • (1 : Matrix Triple Triple ℂ) := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext i j
    simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
  rw [← scalar]
  exact H

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem lift_neg (f : Face I) (M : Matrix Triple Triple ℂ) : liftFace f (-M) = -liftFace f M := by
  ext s t
  simp [liftFace,Matrix.kroneckerMap_apply]

theorem face_quadratic_upper (z : ℝ) (f : Face I) (v : Word I → ℂ) :
    (star v ⬝ᵥ (liftFace f (h z-e z • 1) *ᵥ v)).re ≤ faceBound z * (star v ⬝ᵥ v).re := by
  have H := (lift_positive f (face_upper z)).dotProduct_mulVec_nonneg v
  rw [← neg_sub, lift_neg, lift_shift,neg_sub,sub_mulVec,smul_mulVec,one_mulVec,
    dotProduct_sub,dotProduct_smul] at H
  simpa [Complex.sub_re,Complex.re_ofReal_mul] using (Complex.nonneg_iff.mp H).1

/-- On a face, use the variation relative to a common phase weight. Spectator
variations and the unweighted on-face tangent contribute zero energy. -/
theorem trial_face_upper (z : ℝ) (f : Face I) (w : I → Word I → ℂ)
    (ho : ∀ i j, i ≠ j → star (w i) ⬝ᵥ w j=0) (φ : I → ℂ) (a : ℂ)
    (hout : ∀ i, i ∉ Set.range f → liftFace f (h z-e z • 1) *ᵥ w i=0)
    (hunw : ∑ i, (liftFace f (h z-e z • 1) *ᵥ w i)=0) (δ : ℝ)
    (hδ : ∀ j, Complex.normSq (φ (f j)-a) ≤ δ) :
    (star (trialVector w φ) ⬝ᵥ (liftFace f (h z-e z • 1) *ᵥ trialVector w φ)).re ≤
      faceBound z * (δ * ∑ j, (star (w (f j)) ⬝ᵥ w (f j)).re) := by
  classical
  let M := liftFace f (h z-e z • 1)
  let b : I → ℂ := fun i => if i∈Set.range f then φ i-a else 0
  have same : M *ᵥ trialVector w φ = M *ᵥ trialVector w b := by
    have aux (i : I) : φ i • (M *ᵥ w i) = b i • (M *ᵥ w i) + a • (M *ᵥ w i) := by
      by_cases h : i∈Set.range f
      · simp only [b,if_pos h,sub_smul,sub_add_cancel]
      · simp only [b,if_neg h,show M *ᵥ w i=0 from hout i h,smul_zero,zero_add]
    simp only [trialVector,Matrix.mulVec_sum,Matrix.mulVec_smul]
    simp_rw [aux]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum,hunw,smul_zero,add_zero]
  have H := form_replace (lift_positive f (physical_posSemidef z)).isHermitian _ _ same
  rw [H]
  apply (face_quadratic_upper z f _).trans
  apply mul_le_mul_of_nonneg_left _ (faceBound_nonneg z)
  rw [trial_inner w ho,Complex.re_sum,Finset.mul_sum]
  let S := Finset.univ.map f
  have hsum : (∑ i ∈ S, ((Complex.normSq (b i) : ℂ)*(star (w i) ⬝ᵥ w i)).re) =
      ∑ i, ((Complex.normSq (b i) : ℂ)*(star (w i) ⬝ᵥ w i)).re := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hr : i∉Set.range f := fun ⟨j,h⟩ => hi (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,h⟩)
    simp only [b,if_neg hr,Complex.normSq_zero,Complex.ofReal_zero,zero_mul,Complex.zero_re]
  rw [← hsum,Finset.sum_map]
  apply Finset.sum_le_sum
  intro j _
  simp only [b,Set.mem_range_self,if_true,Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_right (hδ j)
    (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg _)).1

end Baxter.XYZ
