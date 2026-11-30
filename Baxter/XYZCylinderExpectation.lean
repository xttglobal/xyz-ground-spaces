/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZInfiniteState
import Baxter.XYZTensorMultiplication
import Baxter.XYZQubitTomography

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
namespace Baxter.XYZ

def localExpectation {V : Type*} [Fintype V] [DecidableEq V] (D : Matrix V V ℂ) :
    Matrix V V ℂ →ₗ[ℂ] ℂ :=
  (Matrix.traceLinearMap V ℂ ℂ).comp (LinearMap.mulLeft ℂ D)

theorem expectation_apply {V : Type*} [Fintype V] [DecidableEq V] (D M : Matrix V V ℂ) :
    localExpectation D M=(D*M).trace := rfl

theorem expectation_nonneg {V : Type*} [Fintype V] [DecidableEq V] {D M : Matrix V V ℂ}
    (hD : D.PosSemidef) (hM : M.PosSemidef) : 0≤localExpectation D M := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  rw [expectation_apply,hB,Matrix.star_eq_conjTranspose,Matrix.trace_mul_cycle']
  simpa only [Matrix.mul_assoc] using (hD.mul_mul_conjTranspose_same B).trace_nonneg

def liftCylinder {I J : Type*} [Fintype J] (e : I ↪ J) (A : Matrix (Word I) (Word I) ℂ) :
    Matrix (Word J) (Word J) ℂ := by
  classical
  exact (A ⊗ₖ (1 : Matrix (Word {j // j ∉ Set.range e}) _ ℂ)).submatrix (wordSplit e) (wordSplit e)

theorem partialDensity_dual {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ↪ J) (D : Matrix (Word J) (Word J) ℂ) (A : Matrix (Word I) (Word I) ℂ) :
    localExpectation (partialDensity e D) A = localExpectation D (liftCylinder e A) := by
  classical
  let q := wordSplit e
  simp only [expectation_apply,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  conv_rhs => rw [← Equiv.sum_comp q.symm]
  conv_rhs => enter [2,x]; rw [← Equiv.sum_comp q.symm]
  simp [q,partialDensity,spectatorSum,liftCylinder,Matrix.kroneckerMap_apply,Matrix.one_apply,Fintype.sum_prod_type,
    Finset.sum_mul,mul_ite]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
  intro t _
  apply Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
  intro j _
  rfl

theorem lift_siteTensor {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ↪ J) (A : I → QubitOp) :
    liftCylinder e (siteTensor A) = siteTensor (inflate e A) := by
  classical
  ext s t
  simp only [liftCylinder,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.one_apply,wordSplit_apply]
  let B := inflate e A
  have active (i) : B (e i)=A i := by
    simp [B,inflate]
  have off (j : {j:J // j∉Set.range e}) : B j.val=1 := by
    have h : ¬∃ i,e i=j.val := j.2
    simp [B,inflate,h]
  change _ = ∏ j, B j (s j) (t j)
  rw [← Fintype.prod_subtype_mul_prod_subtype (·∈Set.range e)]
  congr 1
  · change (∏ i, A i (s (e i)) (t (e i))) = _
    calc
      _ = ∏ i, B (e i) (s (e i)) (t (e i)) := by simp only [active]
      _ = _ := Equiv.prod_comp e.toEquivRange (fun j => B j.val (s j.val) (t j.val))
    exact Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  · simp [off,Matrix.one_apply,Fintype.prod_boole,funext_iff]

end Baxter.XYZ
