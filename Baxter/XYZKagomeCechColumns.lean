/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCechExterior
import Baxter.XYZCechSpinGrading
import Baxter.XYZCechElimination

/-! The physical Čech--Koszul columns and their ordinary filtration. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {n k x y : ℕ} (e : Fin n ≃ Edge x y)
variable (index : Fin k → (Cell x y × Bool) × Bool) (z : ℂ)

private abbrev physicalFamily := (physicalSubsetRows e index z).family

private def productDegree (p : ℕ) (q : ℤ) : Submodule ℂ (physicalFamily e index z) where
  carrier := {v | ∀ s, v s ∈ laurentGrade (spinTwist e index s) q ∧ (s.card≠p → v s=0)}
  zero_mem' := fun _ => ⟨Submodule.zero_mem _,fun _ => rfl⟩
  add_mem' := fun {u v} hu hv s => ⟨Submodule.add_mem _ (hu s).1 (hv s).1,
    fun h => by change u s+v s=0; rw [(hu s).2 h,(hv s).2 h,add_zero]⟩
  smul_mem' := fun r v hv s => ⟨Submodule.smul_mem _ r (hv s).1,
    fun h => by change r • v s=0; rw [(hv s).2 h,smul_zero]⟩

private def columnDifferential : physicalFamily e index z →ₗ[ℂ] physicalFamily e index z :=
  LinearMap.pi (fun s => (laurentColumn (spinTwist e index s)).D.comp (LinearMap.proj s))

private theorem column_boundary_commute (v : physicalFamily e index z) :
    columnDifferential e index z ((physicalSubsetRows e index z).boundary v) =
      (physicalSubsetRows e index z).boundary (columnDifferential e index z v) := by
  let K := physicalSubsetRows e index z
  funext s
  change (laurentColumn _).D (K.boundary v s) = K.boundary _ s
  rw [K.boundary_apply,K.boundary_apply,map_sum (laurentColumn (spinTwist e index s)).D]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a∈s
  · simp [SubsetRows.summand,ha]
  · simp only [SubsetRows.summand,dif_neg ha,LinearMap.smul_apply,LinearMap.comp_apply,
      LinearMap.proj_apply,map_smul]
    exact congrArg (insertionSign s a • ·) (rowBetween_chain e z _ _ _ _ (spinTwist_insert e index s a ha) _)

private theorem physical_row_grade (s : Finset (Fin k)) (a : Fin k) (ha : a∉s) (q : ℤ)
    (v : (laurentColumn (spinTwist e index (insert a s))).space)
    (hv : v ∈ laurentGrade _ q) :
    (physicalSubsetRows e index z).row s a ha v ∈ laurentGrade (spinTwist e index s) q := by
  have gr {d d' : LaurentIndex n} (u : Cell x y × Bool) (p : Bool) (hw : d'=addPowers d (rowWidth e u))
      (w : (laurentColumn d).space) (h : w ∈ laurentGrade d q) :
      rowBetween e z u p d d' hw w ∈ laurentGrade d' q := by
    subst d'
    change physicalCechRow e z d u p w ∈ _
    rw [physicalCechRow,LinearMap.sum_apply]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (multiplyMonomial_grade _ _ _ _ _ h))
  exact gr _ _ (spinTwist_insert e index s a ha) v hv

/-- All physical Koszul rows, alternating over their exterior indices, and
all affine and overlap terms of the ambient spin product. -/
def physicalColumns : Columns where
  C _ := ModuleCat.of ℂ (physicalFamily e index z)
  G := productDegree e index z
  V p := (-1:ℂ)^p • columnDifferential e index z
  H _ := (physicalSubsetRows e index z).boundary
  vv p v := by
    funext s
    change (-1:ℂ)^p • (laurentColumn _).D ((-1:ℂ)^p • (laurentColumn _).D _) = 0
    rw [map_smul,(laurentColumn (spinTwist e index s)).square,smul_zero,smul_zero]
  hh _ v := (physicalSubsetRows e index z).boundary_square v
  vh p v := by
    change (-1:ℂ)^p • columnDifferential e index z ((physicalSubsetRows e index z).boundary v) =
      -((physicalSubsetRows e index z).boundary ((-1:ℂ)^(p+1) • _))
    rw [column_boundary_commute,map_smul,pow_succ,mul_neg_one,neg_smul,neg_neg]
  gv p q v h s := by
    constructor
    · apply Submodule.smul_mem
      intro k
      exact cubeD_grade _ _ _ ((h s).1 k)
    · intro hs
      change (-1:ℂ)^p • (laurentColumn _).D (v s) = 0
      rw [(h s).2 hs,map_zero,smul_zero]
  gh p q v h s := by
    let K := physicalSubsetRows e index z
    change K.boundary v s ∈ _ ∧ _
    rw [K.boundary_apply]
    constructor
    · apply Submodule.sum_mem
      intro a _
      by_cases ha : a∈s
      · simp [SubsetRows.summand,ha]
      · rw [SubsetRows.summand,dif_neg ha]
        exact Submodule.smul_mem _ (insertionSign s a) (physical_row_grade e index z s a ha q _ (h _).1)
    · intro hs
      apply Finset.sum_eq_zero
      intro a _
      by_cases ha : a∈s
      · simp [SubsetRows.summand,ha]
      · have ht : (insert a s).card ≠ p+1 := by simpa [Finset.card_insert_of_notMem ha] using hs
        simp [SubsetRows.summand,ha,(h _).2 ht]

end Baxter.XYZ.Cech
