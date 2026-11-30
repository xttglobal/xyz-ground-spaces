/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! Real, odd scattering phases and estimates uniform in the strip width. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real

def phaseTerm (r t : ℝ) (j : ℕ) :=
  r^(j+1)/((j:ℝ)+1)*sin (2*((j:ℝ)+1)*t)

def phaseCorrection (r t : ℝ) := ∑' j,phaseTerm r t j

def rootPhase (r t : ℝ) := 2*(t+phaseCorrection r t)

theorem phase_term_bound {r : ℝ} (hr : 0≤r) (t : ℝ) (j : ℕ) :
    |phaseTerm r t j|≤r^(j+1) := by
  rw [phaseTerm,abs_mul,abs_of_nonneg (by positivity : 0≤r^(j+1)/((j:ℝ)+1))]
  calc
    _≤r^(j+1)/((j:ℝ)+1)*1 := mul_le_mul_of_nonneg_left (abs_sin_le_one _) (by positivity)
    _≤r^(j+1) := by rw [mul_one]; exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) j])

theorem phase_term_summable {r : ℝ} (hr : 0≤r) (h1 : r<1) (t : ℝ) : Summable (phaseTerm r t) := by
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hr h1).mul_right r)
  intro j; simpa only [Real.norm_eq_abs,←pow_succ] using phase_term_bound hr t j

theorem phase_odd (r t : ℝ) : phaseCorrection r (-t)= -phaseCorrection r t := by
  simp [phaseCorrection,phaseTerm,tsum_neg]

theorem phase_crystal (t : ℝ) : phaseCorrection 0 t=0 := by simp [phaseCorrection,phaseTerm]

theorem phase_correction_lipschitz {r : ℝ} (hr : 0≤r) (h1 : r<1) (s t : ℝ) :
    |phaseCorrection r s-phaseCorrection r t|≤(2*r/(1-r))*|s-t| := by
  rw [phaseCorrection,phaseCorrection,←(phase_term_summable hr h1 s).tsum_sub (phase_term_summable hr h1 t)]
  have sum := ((hasSum_geometric_of_lt_one hr h1).mul_right (2*r*|s-t|))
  have bound (j : ℕ) : ‖phaseTerm r s j-phaseTerm r t j‖≤r^j*(2*r*|s-t|) := by
    simp only [Real.norm_eq_abs,phaseTerm,←mul_sub,abs_mul,abs_of_nonneg
      (by positivity : 0≤r^(j+1)/((j:ℝ)+1))]
    apply (mul_le_mul_of_nonneg_left (abs_sin_sub_sin_le _ _) (by positivity : 0≤r^(j+1)/((j:ℝ)+1))).trans
    rw [←mul_sub,abs_mul,abs_of_nonneg (by positivity : 0≤2*((j:ℝ)+1)),pow_succ]
    have hh : (j:ℝ)+1≠0 := by positivity
    apply le_of_eq
    field_simp
  have H := tsum_of_norm_bounded sum bound
  rw [Real.norm_eq_abs] at H
  convert H using 1
  ring

end Baxter.XYZ.Honeycomb.Bethe
