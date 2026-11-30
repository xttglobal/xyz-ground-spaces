/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeFullJacobian
import Baxter.XYZKagomeSubsetKoszul
import Baxter.XYZKagomeCechExterior
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! The concrete map from an affine negative physical Koszul cycle to
the exterior coefficients tested by the six phase Jacobians. -/
noncomputable section
open MvPolynomial
namespace Baxter.XYZ
open LocalKoszul Cech Collision

variable {k x y : ℕ} (index : Fin k ≃ (Cell x y × Bool) × Bool)

def polynomialRows (z : ℂ) (s : Word (Edge x y)) (i : Fin k) : ChartRing x y :=
  chartFaceRow z s (index i).1 (index i).2

def evaluatedExterior (a : ExteriorArray k (ChartRing x y)) (t : Edge x y → ℂ) : ExteriorArray k ℂ :=
  fun s => aeval t (a s)

def partialRow (z : ℂ) (s : Word (Edge x y)) (t : Edge x y → ℂ) (j : Edge x y) (i : Fin k) : ℂ :=
  aeval t (pderiv j (polynomialRows index z s i))

private theorem derivative_sign (v : Finset (Fin k)) (i : Fin k) (j : Edge x y) :
    pderiv j ((-1 : ChartRing x y)^(v.filter (· < i)).card)=0 := by
  rw [show ((-1 : ChartRing x y)^(v.filter (· < i)).card)=C ((-1:ℂ)^(v.filter (· < i)).card) from by simp]
  exact pderiv_C

/-- Differentiation of the Koszul cycle equation annihilates
the exterior coefficients by every physical Jacobian covector. -/
theorem negative_cycle_jacobian (z : ℂ) (s : Word (Edge x y)) (t : Edge x y → ℂ)
    (point : ∀ i,aeval t (polynomialRows index z s i)=0)
    (a : ExteriorArray k (ChartRing x y)) (closed : arrayD (polynomialRows index z s) a=0)
    (j : Edge x y) : arrayD (partialRow index z s t j) (evaluatedExterior a t)=0 := by
  funext S
  have H := congrArg (fun r : ChartRing x y => aeval t (pderiv j r)) (congrFun closed S)
  change aeval t (pderiv j (∑ i,arrayTerm (polynomialRows index z s) a S i))=aeval t (pderiv j 0) at H
  simp only [map_sum,map_zero] at H
  refine (Finset.sum_congr rfl (fun i _ => ?_)).trans H
  by_cases hi : i∈S
  · simp [arrayTerm,hi]
  · have zi : eval t (polynomialRows index z s i)=0 := point i
    simp [arrayTerm,hi,partialRow,evaluatedExterior,zi]
    ring

/-- Adding an affine physical Koszul boundary does not change the
exterior coefficient array at a point of the physical face scheme. -/
theorem negative_boundary_reduces_zero (z : ℂ) (s : Word (Edge x y)) (t : Edge x y → ℂ)
    (point : ∀ i,aeval t (polynomialRows index z s i)=0) (b : ExteriorArray k (ChartRing x y)) :
    evaluatedExterior (arrayD (polynomialRows index z s) b) t=0 := by
  funext S
  change aeval t (∑ i,arrayTerm _ b S i)=0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have zi : eval t (polynomialRows index z s i)=0 := point i
  by_cases hi : i∈S <;> simp [arrayTerm,hi,zi]

private theorem uniform_polynomial (z : ℂ) (v : Cell x y × Bool) (p : Bool) :
    chartFaceRow z (fun _ => false) v p=if p=false then firstRow (C z) (X ∘ honeycombFace v) else
      secondRow (C z) (X ∘ honeycombFace v) := by
  simpa only [aeval_X_left_apply,algebraMap_eq] using uniform_chart_row z false p (X : Edge x y → ChartRing x y) v

/-- The derivative in any site coordinate is the unit first difference
of the physical face polynomial, since the three incident sites are distinct. -/
theorem negative_partial_difference (z : ℂ) (t : Edge x y → ℂ) (v : Cell x y × Bool) (p : Bool) (j : Edge x y) :
    aeval t (pderiv j (chartFaceRow z (fun _ => false) v p)) =
      aeval (Function.update t j (t j+1)) (chartFaceRow z (fun _ => false) v p)-
        aeval t (chartFaceRow z (fun _ => false) v p) := by
  let f := honeycombFace v
  have h01 : f 0≠f 1 := f.injective.ne (by decide)
  have h02 : f 0≠f 2 := f.injective.ne (by decide)
  have h12 : f 1≠f 2 := f.injective.ne (by decide)
  rw [uniform_polynomial]
  by_cases h0 : f 0=j
  · subst j
    cases p <;> simp [firstRow,secondRow,Function.comp_apply,←show f=honeycombFace v from rfl,
      h01.symm,h02.symm] <;> ring
  by_cases h1 : f 1=j
  · subst j
    cases p <;> simp [firstRow,secondRow,Function.comp_apply,←show f=honeycombFace v from rfl,
      h01,h12.symm] <;> ring
  by_cases h2 : f 2=j
  · subst j
    cases p <;> simp [firstRow,secondRow,Function.comp_apply,←show f=honeycombFace v from rfl,
      h02,h12] <;> ring
  · cases p <;> simp [firstRow,secondRow,Function.comp_apply,←show f=honeycombFace v from rfl,
      h0,h1,h2]

end Baxter.XYZ
