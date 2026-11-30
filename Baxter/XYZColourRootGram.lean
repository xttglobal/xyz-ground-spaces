/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootModes
import Mathlib.Data.Nat.Dist
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Positivity of the scalar resolvent kernel for the nested root
density equations. The real exponential Gram integral gives every
finite Toeplitz test used in Fejér summation. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Matrix Real MeasureTheory Set

def cauchyKernel {ι : Type*} (A : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of (fun i j => A i*A j/((A i)^2+(A j)^2))

theorem cauchyKernel_positive {ι : Type*} [Fintype ι] (A : ι → ℝ) (hA : ∀ i,0<A i) :
    (cauchyKernel A).PosSemidef := by
  classical
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    simp [cauchyKernel,Matrix.conjTranspose_apply,mul_comm,add_comm]
  · intro b
    let term (i j : ι) (x : ℝ) := (b i*A i*(b j*A j))*exp ((-((A i)^2+(A j)^2))*x)
    have hneg (i j : ι) : -((A i)^2+(A j)^2)<0 := by
      exact neg_lt_zero.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hA i)) (sq_nonneg _))
    have int (i j : ι) : IntegrableOn (term i j) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (hneg i j) 0).const_mul _
    have entry (i j : ι) : ∫ x in Ioi 0,term i j x=b i*(cauchyKernel A i j*b j) := by
      unfold term
      rw [integral_const_mul,integral_exp_mul_Ioi (hneg i j)]
      simp only [mul_zero,exp_zero,cauchyKernel,of_apply,div_neg]
      ring
    have nh (x : ℝ) : 0≤∑ i,∑ j,term i j x := by
      let f (i : ι) := (b i*A i)*exp (-((A i)^2)*x)
      have e (i j : ι) : term i j x=f i*f j := by
        unfold term f
        rw [show -((A i)^2+(A j)^2)*x= -((A i)^2)*x+ -((A j)^2)*x from by ring,exp_add]
        ring
      simp_rw [e,←Finset.mul_sum]
      rw [←Finset.sum_mul]
      exact mul_self_nonneg _
    have H := integral_nonneg_of_ae (μ:=volume.restrict (Ioi 0)) (Filter.Eventually.of_forall nh)
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => int i j))] at H
    simp_rw [integral_finsetSum _ (fun j _ => int _ j),entry] at H
    simpa only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,Finset.mul_sum] using H

def spinResolvent (a : ℝ) := a/(1+a^2)

theorem gram_mode {r : ℝ} (hr : 0<r) (i j : ℕ) :
    cauchyKernel (fun k : ℕ => r^k) i j=spinResolvent (r^i.dist j) := by
  have go (i j : ℕ) (h : i≤j) :
      r^i*r^j/((r^i)^2+(r^j)^2)=spinResolvent (r^(j-i)) := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [pow_add,Nat.add_sub_cancel_left,spinResolvent]
    field_simp [hr.ne']
  change r^i*r^j/((r^i)^2+(r^j)^2)=_
  rcases le_total i j with h|h
  · rw [Nat.dist_eq_sub_of_le h]
    exact go i j h
  · rw [Nat.dist_eq_sub_of_le_right h,mul_comm,add_comm]
    exact go j i h

theorem resolvent_power_positive (n : ℕ) {r : ℝ} (hr : 0<r) (p : ℕ) :
    (Matrix.of fun i j : Fin n => (spinResolvent (r^i.val.dist j.val))^p).PosSemidef := by
  classical
  have hp : (Matrix.of fun i j : Fin n => spinResolvent (r^i.val.dist j.val)).PosSemidef := by
    convert cauchyKernel_positive (fun i : Fin n => r^i.val) (by intro i; positivity) using 1
    ext i j
    exact (gram_mode hr _ _).symm
  induction p with
  | zero =>
    simpa [Matrix.vecMulVec] using (posSemidef_vecMulVec_self_star (fun _ : Fin n => (1:ℝ)))
  | succ p ih =>
    convert! ih.hadamard hp using 1

end Baxter.XYZ.Honeycomb.Bethe
