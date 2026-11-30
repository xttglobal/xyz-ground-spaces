/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZFace
import Mathlib.Analysis.Convex.StdSimplex

noncomputable section
open Matrix
open scoped ComplexOrder
namespace Baxter.XYZ

abbrev QubitOp := Matrix Bool Bool ℂ
abbrev Observation := Fin 3 × Bool

private def spinComponent (i : Fin 3) : QubitOp := if i=0 then sx else if i=1 then sy else sz

/-- One of the six effects obtained by choosing x,y,z uniformly and measuring
the corresponding component of a spin one-half. -/
def effect (o : Observation) : QubitOp :=
  (1/6:ℂ) • 1 + ((if o.2 then (-1:ℂ) else 1)/3) • spinComponent o.1

def dualEffect (o : Observation) : QubitOp := (9:ℂ) • effect o - 1

local macro "compute_qubit" : tactic => `(tactic|
  norm_num [show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide, effect,dualEffect,spinComponent,Matrix.cons_val,sx,sy,sz,Matrix.trace,Matrix.mul_apply,
    Matrix.one_apply,Matrix.conjTranspose_apply,Matrix.vecHead,Matrix.vecTail,
    Complex.I_sq, Fintype.sum_bool,Fintype.sum_prod_type,Fin.sum_univ_three] <;>
  try ring_nf <;> norm_num [Complex.I_sq] <;> ring)

theorem effect_hermitian (o : Observation) : (effect o).IsHermitian := by
  obtain ⟨j,b⟩ := o
  ext i k
  fin_cases j <;> cases b <;> cases i <;> cases k <;> compute_qubit

theorem effect_positive (o : Observation) : (effect o).PosSemidef := by
  have H : effect o = (3:ℂ) • ((effect o)ᴴ * effect o) := by
    rw [(effect_hermitian o).eq]
    obtain ⟨j,b⟩ := o
    ext i k
    fin_cases j <;> cases b <;> cases i <;> cases k <;> compute_qubit
  rw [H]
  exact (posSemidef_conjTranspose_mul_self _).smul (by norm_num)

theorem effects_sum : (∑ o : Observation, effect o) = 1 := by
  ext i k
  cases i <;> cases k <;> simp only [Matrix.sum_apply] <;> compute_qubit

theorem dual_trace (o : Observation) : (dualEffect o).trace = 1 := by
  obtain ⟨j,b⟩ := o
  fin_cases j <;> cases b <;> compute_qubit

theorem dual_hermitian (o : Observation) : (dualEffect o).IsHermitian := by
  obtain ⟨j,b⟩ := o
  ext i k
  fin_cases j <;> cases b <;> cases i <;> cases k <;> compute_qubit

/-- Frame identity for arbitrary complex observables, including matrix units. -/
theorem reconstruct_observable (A : QubitOp) :
    (∑ o : Observation, (dualEffect o * A).trace • effect o) = A := by
  ext i k
  cases i <;> cases k <;> simp only [Matrix.sum_apply] <;> compute_qubit

/-- Conditional single-spin matrix determined by the marginal frequencies. -/
def reconstructDensity (p : stdSimplex ℝ Observation) : QubitOp :=
  ∑ o, (p.val o : ℂ) • dualEffect o

theorem reconstructed_trace (p : stdSimplex ℝ Observation) :
    (reconstructDensity p).trace=1 := by
  simp only [reconstructDensity,Matrix.trace_sum,Matrix.trace_smul,dual_trace,smul_eq_mul,mul_one]
  exact_mod_cast p.property.2

theorem reconstructed_hermitian (p : stdSimplex ℝ Observation) :
    (reconstructDensity p).IsHermitian := by
  unfold Matrix.IsHermitian reconstructDensity
  simp only [Matrix.conjTranspose_sum,Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
    (dual_hermitian _).eq]

/-- Saturation of the two-copy swap suffices to show that a trace-one two-by-two
Hermitian matrix is an orthogonal projection. -/
theorem qubit_projection_of_swap (D : QubitOp) (hD : D.IsHermitian) (h1 : D.trace=1)
    (h2 : (D*D).trace=1) : D*D=D ∧ D.PosSemidef := by
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_bool] at h1 h2
  simp only [Matrix.mul_apply,Fintype.sum_bool] at h2
  have detzero : D false false*D true true = D false true*D true false := by
    linear_combination ((D true true+D false false+1)*h1-h2)/2
  have hid : D*D=D := by
    ext i j
    cases i <;> cases j <;> simp only [Matrix.mul_apply,Fintype.sum_bool]
    · linear_combination D false false*h1-detzero
    · linear_combination D false true*h1
    · linear_combination D true false*h1
    · linear_combination D true true*h1-detzero
  refine ⟨hid,?_⟩
  convert posSemidef_conjTranspose_mul_self D using 1
  rw [hD.eq,hid]

end Baxter.XYZ
