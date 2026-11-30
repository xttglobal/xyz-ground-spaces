/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeNormalizationMarks
import Baxter.XYZKagomeNormalizationRoots

noncomputable section
open PowerSeries
namespace Baxter.XYZ.Collision

/-- Formal coordinates for a branch with the first colour a singleton. The two
repeated rays have slopes u+X and u−X and their difference is a uniformizer. -/
structure Arc (z a : ℂ) where
  center : Disc
  singleton : Disc
  center_at_zero : constantCoeff center = a
  distinct : constantCoeff singleton ≠ a
  first : C z + singleton*(center+X) + (center+X)*(center-X) + (center-X)*singleton = 0
  second : singleton + (center+X) + (center-X) + C z*singleton*(center+X)*(center-X) = 0

/-- Every repeated slope of the physical phase equations has such a formal arc. -/
theorem has_arc (z : ℝ) (hz : 0 < z) (h1 : z < 1) (a : ℝ) (ha : repeatedEquation z a = 0) :
    Nonempty (Arc (z:ℂ) (a:ℂ)) := by
  have ha₀ : a ≠ 0 := by rintro rfl; simp [repeatedEquation,hz.ne'] at ha
  let b : ℂ := (z:ℂ)^2-3
  let s : ℂ := 2*z*(a:ℂ)^2 + b
  have hr : (z:ℂ)*a^4+b*(a:ℂ)^2+z = 0 := by dsimp [b]; exact_mod_cast ha
  have hdisc : s^2 = b^2-4*(z:ℂ)^2 := by dsimp [s]; linear_combination 4*(z:ℂ)*hr
  have hsn : s ≠ 0 := by
    intro h
    have h0 : (z^2-1)*(z^2-9) = 0 := by
      apply Complex.ofReal_injective
      push_cast
      dsimp [b] at hdisc
      rw [h] at hdisc
      linear_combination -hdisc
    rcases mul_eq_zero.mp h0 with h|h <;> nlinarith [sq_nonneg (z+1),mul_pos hz (sub_pos.mpr h1)]
  have haz : (a:ℂ) ≠ 0 := by exact_mod_cast ha₀
  have hzc : (z:ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  let rad : Disc := C (s^2) + C (16*(z:ℂ))*X^2
  obtain ⟨w,hw,hwsq⟩ := disc_square_root rad s hsn (by simp [rad])
  let v := C ((2*(z:ℂ))⁻¹) * (w-C b)
  have hv : (2*C (z:ℂ))*v = w-C b := by
    rw [show 2*C (z:ℂ) = C (2*(z:ℂ)) by rw [map_mul,map_ofNat]]
    simp [v,← mul_assoc,← map_mul,hzc]
  have hv0 : constantCoeff v = (a:ℂ)^2 := by
    simp [v,hw,s]
    field_simp
  have hvc : C (z:ℂ)*v^2 + C b*v + C (z:ℂ) = 4*X^2 := by
    have hdc := congrArg (C (R:=ℂ)) hdisc
    simp only [map_sub,map_mul,map_pow,map_ofNat] at hdc
    change w^2 = C (s^2) + C (16*(z:ℂ))*X^2 at hwsq
    simp only [map_pow,map_mul,map_ofNat] at hwsq
    apply mul_left_cancel₀ (show (4:Disc)*C (z:ℂ) ≠ 0 by
      apply mul_ne_zero _ (by simpa using hzc)
      intro e
      have := congrArg (constantCoeff (R:=ℂ)) e
      norm_num only [map_ofNat,map_zero] at this)
    linear_combination (2*C (z:ℂ)*v+w+C b)*hv + hwsq + hdc
  obtain ⟨u,hu, husq⟩ := disc_square_root (v+X^2) (a:ℂ) haz (by simp [hv0])
  let t : Disc := -(C (z:ℂ)+v)*(2*u)⁻¹
  have hu₀ : constantCoeff (2*u) ≠ 0 := by rw [map_mul,map_ofNat,hu]; exact mul_ne_zero (by norm_num) haz
  have htu : t*(2*u) = -(C (z:ℂ)+v) := by
    simp only [t,mul_assoc,PowerSeries.inv_mul_cancel _ hu₀,mul_one]
  refine ⟨⟨u,t,hu,?_,?_,?_⟩⟩
  · intro h
    have hu' := congrArg (constantCoeff (R:=ℂ)) htu
    simp only [map_mul,map_neg,map_add,map_ofNat,constantCoeff_C,h,hu,hv0] at hu'
    have hh : a*(2*a) = -(z+a^2) := by exact_mod_cast hu'
    nlinarith [sq_nonneg a]
  · linear_combination htu + husq
  · have hbn : C b = (C (z:ℂ))^2-3  := by simp only [b,map_sub,map_pow,map_ofNat]
    have hMul : (2*u) ≠ 0 := fun h => hu₀ (by simp [h])
    apply mul_left_cancel₀ hMul
    linear_combination (1+C (z:ℂ)*v)*htu + (4+2*u*C (z:ℂ)*t)*husq - hvc + v*hbn

end Baxter.XYZ.Collision
