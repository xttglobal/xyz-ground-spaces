/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! Fourier modes of the two nested root densities for three colours.
The zero modes retain the two sector populations after dividing by strip width. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe

def modeDen (a : ℝ) := 1+a^2+a^4
def firstMode (a : ℝ) := a*(1+a^2)/modeDen a
def secondMode (a : ℝ) := a^2/modeDen a

theorem modeDen_pos (a : ℝ) : 0 < modeDen a := by
  unfold modeDen
  positivity

theorem mode_equations (a : ℝ) :
    (1+a^2)*firstMode a-a*secondMode a=a ∧ (1+a^2)*secondMode a-a*firstMode a=0 := by
  have h := (modeDen_pos a).ne'
  constructor <;> unfold firstMode secondMode <;> field_simp [h] <;> unfold modeDen <;> ring

theorem mode_unique (a b c : ℝ) (h : (1+a^2)*b-a*c=a) (g : (1+a^2)*c-a*b=0) :
    b=firstMode a ∧ c=secondMode a := by
  have nz := (modeDen_pos a).ne'
  constructor
  · apply (eq_div_iff nz).mpr
    unfold modeDen
    linear_combination (1+a^2)*h+a*g
  · apply (eq_div_iff nz).mpr
    unfold modeDen
    linear_combination a*h+(1+a^2)*g

theorem mode_coercive (a s t : ℝ) :
    (3/4:ℝ)*(s^2+t^2)≤(1+a^2)*(s^2+t^2)-2*a*s*t := by
  have h : (1+a^2)*(s^2+t^2)-2*a*s*t-(3/4)*(s^2+t^2)=
      (((a-1/2)*(s+t))^2+((a+1/2)*(s-t))^2)/2 := by ring
  linarith [sq_nonneg ((a-1/2)*(s+t)),sq_nonneg ((a+1/2)*(s-t))]

theorem mode_bounds {a : ℝ} (ha : 0≤a) :
    0≤firstMode a ∧ firstMode a≤a ∧ 0 ≤ secondMode a ∧ secondMode a≤a^2 := by
  have h := modeDen_pos a
  refine ⟨div_nonneg (by positivity) h.le,(div_le_iff₀ h).mpr ?_,div_nonneg (sq_nonneg a) h.le,
    (div_le_iff₀ h).mpr ?_⟩
  · unfold modeDen
    nlinarith [show 0≤a^5 by positivity]
  · unfold modeDen
    nlinarith [sq_nonneg (a^2),sq_nonneg (a^3)]

theorem mode_masses : firstMode 1=2/3 ∧ secondMode 1=1/3 := by
  norm_num [firstMode,secondMode,modeDen]

theorem mode_energy (a : ℝ) :
    (1-a^2)*secondMode a=(a^2-2*a^4+a^6)/(1-a^6) := by
  by_cases h : a^2=1
  · have t : a^6=1 := by
      calc
        a^6=(a^2)^3 := by ring
        _=1 := by rw [h,one_pow]
    simp [h,t]
  · have den : 1-a^6=(1-a^2)*modeDen a := by unfold modeDen; ring
    have nz : 1-a^2≠0 := sub_ne_zero.mpr (Ne.symm h)
    rw [den,secondMode]
    field_simp [nz,(modeDen_pos a).ne']
    ring

end Baxter.XYZ.Honeycomb.Bethe
