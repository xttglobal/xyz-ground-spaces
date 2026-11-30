/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootResidual
import Baxter.XYZColourRootConvolution
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Directional derivative of the finite nested Bethe residual, including
its diagonal counting-function part and both empirical convolution terms. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real

def jacobianField {m : ℕ} (r : ℝ) (w h : Roots m) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun x => kernelRow (3*m) (r^2) w.1 h.1 x-kernelRow (3*m) r w.2 h.2 x,
   fun x => kernelRow (3*m) (r^2) w.2 h.2 x-kernelRow (3*m) r w.1 h.1 x)

def gaudinApply {m : ℕ} (r : ℝ) (w h : Roots m) : Roots m :=
  (fun i => derivativeFirst r w (w.1 i)*h.1 i+(jacobianField r w h).1 (w.1 i),
   fun i => derivativeSecond r w (w.2 i)*h.2 i+(jacobianField r w h).2 (w.2 i))

theorem rootResidual_hasLineDeriv {m : ℕ} (hm : 0<m) {r : ℝ} (hr : 0≤r) (h1 : r<1) (w h : Roots m) :
    HasDerivAt (fun t : ℝ => rootResidual r (w+t • h)) (gaudinApply r w h) 0 := by
  have mp : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  have lin (x v : ℝ) : HasDerivAt (fun t : ℝ => x+t*v) v 0 := by
    simpa only [one_mul,id_eq] using ((hasDerivAt_id (0:ℝ)).mul_const v).const_add x
  have row {d : ℕ} (q z : Fin d → ℝ) {s : ℝ} (hs : 0≤s) (hs1 : s<1) (x v : ℝ) :
      HasDerivAt (fun t : ℝ => ∑ j,rootPhase s ((x+t*v)-(q j+t*z j)))
        (∑ j,(2*phaseKernel s (x-q j))*(v-z j)) 0 := by
    apply HasDerivAt.fun_sum
    intro j _
    have der := (lin x v).sub (lin (q j) (z j))
    have e := (rootPhase_derivative hs hs1 (x-q j)).comp_of_eq 0 der (by simp)
    simpa only [Function.comp_def,Pi.sub_apply] using e
  have ext (x v : ℝ) : HasDerivAt (fun t : ℝ => rootPhase r (x+t*v)) (2*phaseKernel r x*v) 0 := by
    simpa only [Function.comp_def] using (rootPhase_derivative hr h1 x).comp_of_eq 0 (lin x v) (by simp)
  have scalar {d : ℕ} (q z : Fin d → ℝ) (s x v : ℝ) :
      (∑ j,(2*phaseKernel s (x-q j))*(v-z j))=
      2*((∑ j,phaseKernel s (x-q j))*v-(∑ j,z j*phaseKernel s (x-q j))) := by
    rw [Finset.sum_mul,←Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  have sq := pow_lt_one₀ hr h1 (by decide : 2≠0)
  apply HasDerivAt.prodMk
  · rw [hasDerivAt_pi]
    intro i
    let x := w.1 i
    let v := h.1 i
    have H := ((((((ext x v).const_mul (3*(m:ℝ))).sub (row w.1 h.1 (sq_nonneg r) sq x v)).add
        (row w.2 h.2 hr h1 x v)).div_const (6*(m:ℝ))).sub_const (indexAngle i/(6*m)))
    convert! H using 1
    rw [scalar,scalar]
    dsimp [gaudinApply,derivativeFirst,jacobianField,kernelRow,x,v]
    field_simp [mp]; ring
  · rw [hasDerivAt_pi]
    intro i
    let x := w.2 i
    let v := h.2 i
    have H := ((((row w.1 h.1 hr h1 x v).sub (row w.2 h.2 (sq_nonneg r) sq x v)).div_const
      (6*(m:ℝ))).sub_const (indexAngle i/(6*m)))
    convert! H using 1
    rw [scalar,scalar]
    dsimp [gaudinApply,derivativeSecond,jacobianField,kernelRow,x,v]
    field_simp [mp]; ring

theorem rootResidual_fderiv_apply {m : ℕ} (hm : 0<m) {r : ℝ} (hr : 0≤r) (h1 : r<1) (w h : Roots m)
    (smooth : DifferentiableAt ℝ (rootResidual r) w) :
    fderiv ℝ (rootResidual r) w h=gaudinApply r w h := by
  rw [←smooth.lineDeriv_eq_fderiv]
  exact (rootResidual_hasLineDeriv hm hr h1 w h).deriv

end Baxter.XYZ.Honeycomb.Bethe
