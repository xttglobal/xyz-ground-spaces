/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeNormalization
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal

noncomputable section
namespace Baxter.XYZ.Collision

private def rootCoefficient (u : Disc) (s : ℂ) : (n : ℕ) → ℂ
  | 0 => s
  | n+1 => (PowerSeries.coeff (n+1) u - ∑ i : Fin n,
      rootCoefficient u s (i.val+1) * rootCoefficient u s (n-i.val)) / (2*s)
termination_by n => n
decreasing_by all_goals omega

/-- Lift either chosen nonzero square root to the complex formal disc. -/
theorem disc_square_root (u : Disc) (s : ℂ) (hs : s ≠ 0)
    (h0 : PowerSeries.constantCoeff u = s^2) :
    ∃ v : Disc, PowerSeries.constantCoeff v = s ∧ v^2 = u := by
  let v : Disc := PowerSeries.mk (rootCoefficient u s)
  have hv (i : ℕ) : PowerSeries.coeff i v = rootCoefficient u s i := PowerSeries.coeff_mk _ _
  refine ⟨v, by simp [v,rootCoefficient],?_⟩
  ext k
  cases k with
  | zero => simpa [pow_two,v,rootCoefficient] using h0.symm
  | succ n =>
    rw [pow_two,PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i v * PowerSeries.coeff j v)]
    simp only [hv]
    rw [Finset.sum_range_succ,Finset.sum_range_succ']
    simp only [Nat.sub_self,Nat.sub_zero,Nat.add_sub_add_right]
    rw [← Fin.sum_univ_eq_sum_range]
    have h := rootCoefficient.eq_2 u s n
    have hm := (eq_div_iff (mul_ne_zero (by norm_num) hs)).mp h
    rw [rootCoefficient.eq_1]
    linear_combination hm

end Baxter.XYZ.Collision
