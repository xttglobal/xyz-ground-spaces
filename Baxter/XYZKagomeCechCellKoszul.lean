/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCellUnit
import Baxter.XYZKagomeCechExterior
import Baxter.XYZKagomeSubsetKoszul

/-! Affine evaluation of the ambient exterior differential at every
cubical cell, with all row coefficients and deletion signs retained. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {n k x y : ℕ} (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool)
variable (c : Fin n → Option Bool)

def affineSample (d : LaurentIndex n) : (laurentColumn d).space →ₗ[ℂ] cellRing c :=
  (trivializeCell d c).toLinearMap.comp ((sample d (List.ofFn c)).codRestrict (cellLaurent d (List.ofFn c))
    (fun v => sample_cellLaurent d v _ List.length_ofFn))

theorem affineSample_row (z : ℂ) (v : Cell x y × Bool) (p : Bool) (d d' : LaurentIndex n)
    (h : d'=addPowers d (rowWidth e v)) (a : (laurentColumn d).space) :
    affineSample c d' (rowBetween e z v p d d' h a) =
      cellCoordinates e c (chartFaceRow z (cellChoice c ∘ e.symm) v p)*affineSample c d a := by
  subst d'
  change affineSample c _ (physicalCechRow e z d v p a)=_
  rw [physical_row_cell_polynomial,Finset.sum_mul]
  simp only [physicalCechRow,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro j _
  have h := cell_monomial d c _ _ (rowPower_le e v j) a
  change rows z p j • (affineSample c _ (multiplyMonomial d _ _ (rowPower_le e v j) a))=_
  rw [show affineSample c _ (multiplyMonomial d _ _ (rowPower_le e v j) a) =
    AddMonoidAlgebra.single (regularMonomial c _ _ (rowPower_le e v j)) 1*affineSample c d a from h,
    ←smul_mul_assoc]
  congr 1
  simp

def affineExterior (z : ℂ) (v : (physicalSubsetRows e index z).family) :
    LocalKoszul.ExteriorArray k (cellRing c) := fun s => affineSample c (spinTwist e index s) (v s)

/-- Evaluating the full horizontal map of the physical product-cover
complex gives the ordered scalar Koszul differential at that cell. -/
theorem affineExterior_boundary (z : ℂ) (v : (physicalSubsetRows e index z).family) :
    affineExterior e index c z ((physicalSubsetRows e index z).boundary v) =
      LocalKoszul.arrayD (cellRows e c index z) (affineExterior e index c z v) := by
  funext s
  change affineSample c _ ((physicalSubsetRows e index z).boundary v s)=_
  rw [SubsetRows.boundary_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i∈s
  · simp [hi,SubsetRows.summand,LocalKoszul.arrayTerm]
  · simp only [SubsetRows.summand,dif_neg hi,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply,
      map_smul,LocalKoszul.arrayTerm,if_neg hi]
    rw [affineSample_row,Algebra.smul_def,insertionSign,map_pow,map_neg,map_one,mul_assoc]
    rfl

end Baxter.XYZ.Cech
