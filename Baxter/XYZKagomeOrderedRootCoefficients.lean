/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomePhysicalGerms

/-! Coefficients of the two residual roots at a fixed ordered phase spin. -/
noncomputable section
namespace Baxter.XYZ.Collision

def pairSum (z u : ℂ) := u*(z^2-1)/(1-z*u^2)
def pairProd (z u : ℂ) := (u^2-z)/(1-z*u^2)

def OrderedRoots (z u v w : ℂ) := z+u*v+v*w+w*u=0 ∧ u+v+w+z*u*v*w=0

theorem roots_denominator {z u v w : ℂ} (hz : z^2≠1) (h : OrderedRoots z u v w) : 1-z*u^2≠0 := by
  intro eq
  have H : (1-z*u^2)*(v+w)=u*(z^2-1) := by linear_combination h.2-z*u*h.1
  rw [eq,zero_mul] at H
  rcases mul_eq_zero.mp H.symm with r|r
  · simp [r] at eq
  · exact hz (sub_eq_zero.mp r)

theorem roots_sum_prod {z u v w : ℂ} (hz : z^2≠1) (h : OrderedRoots z u v w) :
    v+w=pairSum z u ∧ v*w=pairProd z u := by
  have ne := roots_denominator hz h
  constructor
  · apply (eq_div_iff ne).mpr
    linear_combination h.2-z*u*h.1
  · apply (eq_div_iff ne).mpr
    linear_combination h.1-u*h.2

end Baxter.XYZ.Collision
