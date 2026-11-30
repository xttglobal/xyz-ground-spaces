/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootModes
import Mathlib.Analysis.SpecificLimits.Normed

/-! Supremum-norm stability of the two-level Fourier equations and
of the smooth counting kernels under finite quantile errors. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real

theorem mode_stability {a s t E : ℝ} (ha : 0≤a) (h : |(1+a^2)*s-a*t|≤E) (g : |(1+a^2)*t-a*s|≤E) :
    |s|≤4/3*E ∧ |t|≤4/3*E := by
  have hE := (abs_nonneg _).trans h
  have d := modeDen_pos a
  have inv : 1+a^2+a≤(4/3)*modeDen a := by
    have factor : (4/3)*modeDen a-(1+a^2+a)=(1+a+a^2)*(2*a-1)^2/3 := by unfold modeDen; ring
    nlinarith [show 0≤(1+a+a^2)*(2*a-1)^2 by positivity]
  have one (u v : ℝ) (hu : |(1+a^2)*u-a*v|≤E) (hv : |(1+a^2)*v-a*u|≤E) : |u|≤4/3*E := by
    apply (le_of_mul_le_mul_left _ d)
    have eq : modeDen a*u=(1+a^2)*((1+a^2)*u-a*v)+a*((1+a^2)*v-a*u) := by unfold modeDen; ring
    calc
      modeDen a*|u|=|modeDen a*u| := by rw [abs_mul,abs_of_pos d]
      _≤(1+a^2)*E+a*E := by
        rw [eq]
        apply (abs_add_le _ _).trans
        simp only [abs_mul,abs_of_nonneg (show 0≤1+a^2 by positivity),abs_of_nonneg ha]
        exact add_le_add (mul_le_mul_of_nonneg_left hu (by positivity)) (mul_le_mul_of_nonneg_left hv ha)
      _≤modeDen a*(4/3*E) := by nlinarith [mul_le_mul_of_nonneg_right inv hE]
  exact ⟨one s t h g,one t s g h⟩

theorem empirical_mode_error {a s t E : ℝ} (ha : 0≤a)
    (h : |(1+a^2)*s-a*t-a|≤E) (g : |(1+a^2)*t-a*s|≤E) :
    |s-firstMode a|≤4/3*E ∧ |t-secondMode a|≤4/3*E := by
  apply mode_stability ha
  · rwa [show (1+a^2)*(s-firstMode a)-a*(t-secondMode a)=(1+a^2)*s-a*t-a from
      by linear_combination -(mode_equations a).1]
  · rwa [show (1+a^2)*(t-secondMode a)-a*(s-firstMode a)=(1+a^2)*t-a*s from
      by linear_combination -(mode_equations a).2]

end Baxter.XYZ.Honeycomb.Bethe
