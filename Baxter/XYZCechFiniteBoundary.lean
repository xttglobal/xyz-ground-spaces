/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechFiniteRows
import Baxter.XYZCechTotal
import Baxter.XYZKagomeCechColumns

noncomputable section
namespace Baxter.XYZ.Cech

variable {n k x y : ℕ} [NeZero x] [NeZero y]
variable (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool) (z : ℂ)

/-- The polynomial on the simultaneous finite chart of the exterior-zero
component of an ambient physical total cochain. -/
def finiteRead : (physicalColumns e index z).Cochain →ₗ[ℂ] ChartRing x y where
  toFun v := finitePolynomial (nameLaurent e (zeroSample _ (v 0 ∅)))
  map_add' a b := by
    change finitePolynomial (nameLaurent e (zeroSample _ (a 0 ∅ + b 0 ∅))) = _
    rw [map_add,map_add,map_add]
  map_smul' r a := by
    change finitePolynomial (nameLaurent e (zeroSample _ (r • a 0 ∅))) = _
    simp

theorem finite_horizontal_mem (v : (physicalSubsetRows e index z).family) :
    finitePolynomial (nameLaurent e (zeroSample _ ((physicalSubsetRows e index z).boundary v ∅))) ∈
      chartFaceIdeal z (fun _ => false) := by
  let K := physicalSubsetRows e index z
  change finitePolynomial (nameLaurent e (zeroSample _ (K.boundary v ∅))) ∈ _
  rw [K.boundary_apply,map_sum,map_sum,map_sum]
  apply Ideal.sum_mem
  intro i _
  simp only [SubsetRows.summand,Finset.notMem_empty,insertionSign,Finset.filter_empty,Finset.card_empty,pow_zero,one_smul]
  change finitePolynomial (nameLaurent e (sample _ _ (rowBetween e _ _ _ _ _ (spinTwist_insert e index ∅ i (by simp)) _))) ∈ _
  rw [sample_rowBetween,numberedFace,pulled_equation]
  exact finite_equation_mem _ _ _ _ (finite_named_support _ _ _)

theorem finite_boundary_mem (v : (physicalColumns e index z).Cochain)
    (hv : (physicalColumns e index z).grade (-1) v) :
    finiteRead e index z ((physicalColumns e index z).D v) ∈ chartFaceIdeal z (fun _ => false) := by
  let P := physicalColumns e index z
  have hzero : v 0 = 0 := by
    funext S
    ext j
    have h := ((hv 0 S).1 j)
    change _ ∈ cubeGrade _ (-1) at h
    change (v 0 S) j = 0
    simpa [cubeGrade_bounds _ (-1) (Or.inl (by norm_num))] using h
  change finitePolynomial (nameLaurent e (zeroSample _ ((P.V 0 (v 0)+P.H 0 (v 1)) ∅))) ∈ _
  rw [hzero,map_zero,zero_add]
  exact finite_horizontal_mem e index z _

/-- Cohomologous total representatives give the same polynomial residue
modulo the face ideal on the finite spin chart. -/
theorem finite_class_congruence (u v : (physicalColumns e index z).totalCycles 0)
    (h : (Submodule.Quotient.mk u : (physicalColumns e index z).totalCohomology 0) = Submodule.Quotient.mk v) :
    finiteRead e index z u.val - finiteRead e index z v.val ∈ chartFaceIdeal z (fun _ => false) := by
  obtain ⟨a,ha,he⟩ := (Submodule.Quotient.eq _).mp h
  rw [←map_sub]
  change (physicalColumns e index z).D a = u.val-v.val at he
  rw [←he]
  exact finite_boundary_mem e index z a ha

end Baxter.XYZ.Cech
