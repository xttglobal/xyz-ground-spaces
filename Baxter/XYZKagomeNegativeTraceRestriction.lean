/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCechColumns
import Baxter.XYZKagomeCechPath
import Baxter.XYZKagomeRefinementCells
import Baxter.XYZCechTotal

/-! Restricting an ambient total cycle to the two uniform
vertices gives the same exterior coefficients at a physical torus
point. The proof telescopes the full cubical differential. -/
noncomputable section
namespace Baxter.XYZ.Cech
open MvPolynomial

variable {n k x y : ℕ} (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool)

def torusValue (F : TorusAlgebra n →ₐ[ℂ] ℂ) : Laurent (Fin n) →ₗ[ℂ] ℂ :=
  F.toLinearMap.comp (AddMonoidAlgebra.coeffLinearEquiv ℂ).symm.toLinearMap

theorem torusValue_row (z : ℂ) (F : TorusAlgebra n →ₐ[ℂ] ℂ) (i : PhysicalRowIndex x y)
    (h : F (chartLaurentMap e false (rowAt x y z false i))=0) (a : Laurent (Fin n)) :
    torusValue F (equation z (numberedFace e i.1) i.2 a)=0 := by
  let v : TorusAlgebra n := (AddMonoidAlgebra.coeffLinearEquiv ℂ).symm a
  have H := refined_row_equation e z i v
  change _=equation z (numberedFace e i.1) i.2 a at H
  rw [←H]
  change F (v*chartLaurentMap e false (rowAt x y z false i))=0
  rw [map_mul,h,mul_zero]

private theorem evaluated_boundary (z : ℂ) (F : TorusAlgebra n →ₐ[ℂ] ℂ)
    (hf : ∀ i,F (chartLaurentMap e false (rowAt x y z false i))=0)
    (v : (physicalSubsetRows e index z).family) (s : Finset (Fin k)) (cell : List (Option Bool)) :
    torusValue F (sample (spinTwist e index s) cell ((physicalSubsetRows e index z).boundary v s))=0 := by
  rw [SubsetRows.boundary_apply,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : i∈s
  · simp [SubsetRows.summand,h]
  · simp only [SubsetRows.summand,dif_neg h,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply,map_smul]
    rw [sample_rowBetween,torusValue_row e z F (index i) (hf _),smul_zero]

/-- The induced section at any exterior cardinality is chart-independent
at physical torus points for every homogeneous total cycle. -/
theorem negative_cycle_transition (z : ℂ) (F : TorusAlgebra n →ₐ[ℂ] ℂ)
    (hf : ∀ i,F (chartLaurentMap e false (rowAt x y z false i))=0)
    {q : ℤ} (v : (physicalColumns e index z).totalCycles q) (p : ℕ) (s : Finset (Fin k)) :
    torusValue F (sample (spinTwist e index s) (vertexCell (List.replicate n true)) (v.val p s))=
      torusValue F (sample (spinTwist e index s) (vertexCell (List.replicate n false)) (v.val p s)) := by
  let d := spinTwist e index s
  let K := physicalSubsetRows e index z
  let D := (laurentColumn d).D
  have H : (-1:ℂ)^p • D (v.val p s)+K.boundary (v.val (p+1)) s=0 :=
    congrFun (congrFun v.property.2 p) s
  have atCell (cell) : torusValue F (sample d cell (D (v.val p s)))=0 := by
    have h := congrArg (fun a => torusValue F (sample d cell a)) H
    change torusValue F (sample d cell ((-1:ℂ)^p • D (v.val p s)+K.boundary (v.val (p+1)) s))=torusValue F (sample d cell 0) at h
    rw [map_add,map_add,map_smul,map_smul,map_zero,map_zero] at h
    have hb : torusValue F (sample d cell (K.boundary (v.val (p+1)) s))=0 := evaluated_boundary e index z F hf _ _ _
    rw [hb,add_zero] at h
    exact (smul_eq_zero.mp h).resolve_left (pow_ne_zero _ (by norm_num : (-1:ℂ)≠0))
  have path (pre : List Bool) (m : ℕ) : torusValue F (pathRestriction d pre m (D (v.val p s)))=0 := by
    induction m generalizing pre with
    | zero => exact map_zero _
    | succ m ih =>
      rw [pathRestriction,LinearMap.add_apply,map_add,atCell,ih,add_zero]
  have f := path [] n
  dsimp only [D] at f
  rw [pathRestriction_d,List.nil_append,List.nil_append,map_sub,sub_eq_zero] at f
  exact f

end Baxter.XYZ.Cech
