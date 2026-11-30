/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeNormalization
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace Baxter.XYZ.Collision

def repeatedEquation (z a : ℝ) := z*a^4+(z^2-3)*a^2+z

private theorem small_root (z : ℝ) (hz : 0 < z) (h1 : z < 1) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ repeatedEquation z a = 0 := by
  have f0 : 0 < repeatedEquation z 0 := by simpa [repeatedEquation] using hz
  have f1 : repeatedEquation z 1 < 0 := by
    simp only [repeatedEquation,one_pow,mul_one]
    nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr h1) (by linarith : 0 < z+3)]
  obtain ⟨a,ha,h⟩ := intermediate_value_Icc' (zero_le_one' ℝ)
    (show ContinuousOn (repeatedEquation z) _ by unfold repeatedEquation; fun_prop) ⟨f1.le, f0.le⟩
  refine ⟨a,lt_of_le_of_ne ha.1 ?_,lt_of_le_of_ne ha.2 ?_,h⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

private def fourValues (a : ℝ) : Fin 4 → ℝ := ![a,-a,a⁻¹,-a⁻¹]

private theorem fourValues_inj {a : ℝ} (ha : 0 < a) (h1 : a < 1) :
    Function.Injective (fourValues a) := by
  have hI : 1 < a⁻¹ := (one_lt_inv₀ ha).mpr h1
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [fourValues] at h ⊢ <;> linarith

/-- The four repeated slopes, including their exhaustiveness among complex slopes. -/
theorem four_repeated_slopes (z : ℝ) (hz : 0 < z) (h1 : z < 1) :
    ∃ a : Fin 4 → ℝ, Function.Injective a ∧
      (∀ i, repeatedEquation z (a i) = 0) ∧
      (∀ t : ℂ, (z:ℂ)*t^4+((z:ℂ)^2-3)*t^2+z = 0 ↔ ∃ i, t = (a i:ℂ)) := by
  obtain ⟨r,hr,hsmall,hroot⟩ := small_root z hz h1
  have hr₀ := hr.ne'
  have hri : repeatedEquation z r⁻¹ = 0 := by
    unfold repeatedEquation at *
    field_simp
    linear_combination hroot
  refine ⟨fourValues r, fourValues_inj hr hsmall,?_,?_⟩
  · intro i
    fin_cases i
    · exact hroot
    · change z*(-r)^4 + (z^2-3)*(-r)^2+z = 0
      unfold repeatedEquation at hroot
      linear_combination hroot
    · exact hri
    · change z*(-r⁻¹)^4 + (z^2-3)*(-r⁻¹)^2+z = 0
      unfold repeatedEquation at hri
      linear_combination hri
  · intro t
    have hroot' : (z:ℂ)*r^4+((z:ℂ)^2-3)*r^2+z = 0 := by exact_mod_cast hroot
    have hrc : (r:ℂ) ≠ 0 := by exact_mod_cast hr₀
    have he : (z:ℂ)*t^4+((z:ℂ)^2-3)*t^2+z =
        z*(t-r)*(t+r)*(t-(r:ℂ)⁻¹)*(t+(r:ℂ)⁻¹) := by
      field_simp
      linear_combination t^2*hroot'
    rw [he]
    have hzc : (z:ℂ) ≠ 0 := by exact_mod_cast hz.ne'
    constructor
    · intro h
      simp only [mul_eq_zero, hzc, false_or, sub_eq_zero] at h
      rcases h with ((h|h)|h)|h
      · exact ⟨0,h⟩
      · exact ⟨1,by simpa [fourValues] using eq_neg_of_add_eq_zero_left h⟩
      · exact ⟨2,by simpa [fourValues] using h⟩
      · exact ⟨3,by simpa [fourValues] using eq_neg_of_add_eq_zero_left h⟩
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [fourValues]

end Baxter.XYZ.Collision
