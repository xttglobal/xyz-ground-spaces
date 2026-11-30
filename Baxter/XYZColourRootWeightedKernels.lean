/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootKernelBounds
import Baxter.XYZColourRootConvolution
import Baxter.XYZColourRootOrder

noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real MeasureTheory

theorem kernel_integral {r : ℝ} (hr : 0≤r) (h1 : r<1) (a t : ℝ) :
    (∫ x in a..a+π,phaseKernel r (x-t))=π := by
  have der (x : ℝ) : HasDerivAt (fun z => rootPhase r (z-t)/2) (phaseKernel r (x-t)) x := by
    have d := ((rootPhase_derivative hr h1 (x-t)).comp x ((hasDerivAt_id x).sub_const t)).div_const 2
    convert! d using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x)
    (((phaseKernel_continuous hr h1).comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)]
  rw [show a+π-t=a-t+π by ring,phase_period]; ring

theorem kernelRow_integral {d : ℕ} (N : ℝ) {r : ℝ} (hr : 0≤r) (h1 : r<1) (q h : Fin d → ℝ) (a : ℝ) :
    (∫ x in a..a+π,kernelRow N r q h x)/π=(∑ i,h i)/N := by
  unfold kernelRow
  rw [intervalIntegral.integral_div,intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul,kernel_integral hr h1]
    rw [←Finset.sum_mul]
    field_simp [pi_ne_zero]
  · intro i _
    exact (continuous_const.mul ((phaseKernel_continuous hr h1).comp (continuous_id.sub continuous_const))).intervalIntegrable _ _

theorem signed_row_bounds {d : ℕ} {N r R : ℝ} (hN : 0<N) (hr : 0≤r) (hb : r≤R) (hR : R<1)
    (q h : Fin d → ℝ) (unit : ∀ i,|h i|≤1) (x y : ℝ) :
    |kernelRow N r q h x|≤(d:ℝ)/N*(1+2*R/(1-R)) ∧
      |kernelRow N r q h x-kernelRow N r q h y|≤(d:ℝ)/N*(4*R/(1-R)^2)*|x-y| := by
  have avg (f : Fin d → ℝ) (M : ℝ) (bound : ∀ i,|f i|≤M) : |(∑ i,f i)/N|≤(d:ℝ)/N*M := by
    rw [abs_div,abs_of_pos hN]
    calc
      _≤(∑ i : Fin d,M)/N := div_le_div_of_nonneg_right
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => bound i))) hN.le
      _=_ := by simp; ring
  constructor
  · apply avg
    intro i
    have a := kernel_deviation hr hb hR (x-q i)
    rw [abs_mul]
    have lo := (abs_le.mp a).1
    have hi := (abs_le.mp a).2
    simpa only [one_mul] using mul_le_mul (unit i) (abs_le.mpr ⟨by linarith,by linarith⟩ :
      |phaseKernel r (x-q i)|≤1+2*R/(1-R)) (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  · rw [kernelRow,kernelRow,←sub_div,←Finset.sum_sub_distrib,mul_assoc]
    apply avg
    intro i
    rw [←mul_sub,abs_mul]
    have u := kernel_lipschitz hr hb hR (x-q i) (y-q i)
    rw [sub_sub_sub_cancel_right] at u
    simpa only [one_mul] using mul_le_mul (unit i) u (abs_nonneg _) (by norm_num : (0:ℝ)≤1)

end Baxter.XYZ.Honeycomb.Bethe
