/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechPhysical

/-! Laurent multiplication by the physical equations before taking cohomology.
The identities descend from the affine intersections to the top Čech row. -/

noncomputable section
namespace Baxter.XYZ.Cech

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Multiplication by the homogeneous physical polynomial in the
trivialization of the common intersection of all spin charts. -/
def equation (z : ℂ) (f : Face J) (p : Bool) : Laurent J →ₗ[ℂ] Laurent J :=
  ∑ j : Triple, rows z p j • (translate (faceExponent f j)).toLinearMap

omit [Fintype J] in
theorem equation_coeff (z : ℂ) (f : Face J) (p : Bool) (v : Laurent J) (k : Monomial J) :
    equation z f p v k = ∑ j : Triple, rows z p j * v (k-faceExponent f j) := by
  simp [equation,LinearMap.sum_apply,Finsupp.finsetSum_apply,translate_coeff]

omit [Fintype J] in
/-- Sections on overlapping faces commute even if two physical faces use
a common spin. -/
theorem equation_comm (z : ℂ) (f g : Face J) (p q : Bool) (v : Laurent J) :
    equation z f p (equation z g q v) = equation z g q (equation z f p v) := by
  ext k
  simp only [equation_coeff,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [sub_right_comm]
  ring

/-- The two Koszul maps of a black face in the affine Laurent model. -/
def koszulTwo (z : ℂ) (f : Face J) : Laurent J →ₗ[ℂ] (Bool → Laurent J) :=
  LinearMap.pi (fun p => if p then equation z f false else -(equation z f true))

def koszulOne (z : ℂ) (f : Face J) : (Bool → Laurent J) →ₗ[ℂ] Laurent J :=
  (equation z f false).comp (LinearMap.proj false) +
    (equation z f true).comp (LinearMap.proj true)

omit [Fintype J] in
theorem koszul_square (z : ℂ) (f : Face J) : (koszulOne z f).comp (koszulTwo z f) = 0 := by
  ext v k
  simp [koszulOne,koszulTwo,equation_comm z f f false true]

/-- The coordinate calculation on cohomology is induced by the second
Koszul map of the homogeneous equations on representatives. -/
theorem faceKoszul_mk (z : ℂ) (f : Face J) (S : J → Bool) (hS : ∀ k, S (f k) = false)
    (v : Laurent J) (p : Bool) : faceKoszul z f S hS (Submodule.Quotient.mk v) p =
      Submodule.Quotient.mk (koszulTwo z f v p) := by
  let Q := (LinearMap.range (lastBoundary (spinDegree S))).mkQ
  change _ = Q _
  cases p <;> simp [faceKoszul,KoszulTensor.coefficient,koszulTwo,equation,
    LinearMap.sum_apply,multiplyTop_mk,Q,Submodule.mkQ_apply,← Finset.sum_neg_distrib]

/-- The sole candidate for a local black H² summand has three doubled
incident whites. Its incoming Čech/Koszul map kills that whole candidate. -/
theorem all_doubled_black_cokernel (z : ℂ) :
    Subsingleton ((Bool → Top (spinDegree (fun _ : Fin 3 => false))) ⧸
      LinearMap.range (faceKoszul z (Function.Embedding.refl (Fin 3)) (fun _ => false) (fun _ => rfl))) :=
  Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr (faceKoszul_onto z _ _ _))

end Baxter.XYZ.Cech
