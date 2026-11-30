/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZMatchingBound
import Baxter.XYZMatchingCount

noncomputable section
open scoped Classical
namespace Baxter.XYZ

/-- Nonnegative matching expression for the ground-space multiplicity in Theorem 1. -/
def matchingWeight (x y : ℕ) [NeZero x] [NeZero y] : ℕ :=
  ∑ M : Matching x y, (x*y+1-cycleCount M) * 2^cycleCount M

/-- The matching expression agrees with the paper's signed integer formula. -/
theorem matchingWeight_eq (x y : ℕ) [NeZero x] [NeZero y] (hx : 2 ≤ x) (hy : 2 ≤ y) :
    (matchingWeight x y : ℤ) = ((x*y : ℤ)+1)*Nat.card (Colouring x y) -
      ∑ M : Matching x y, (cycleCount M : ℤ) * 2^cycleCount M := by
  classical
  have hc (M : Matching x y) : cycleCount M ≤ x*y+1 := by
    have := honeycomb_cycle_bound x y hx hy M
    omega
  rw [matchingWeight, honeycomb_matching_identity x y hx hy]
  push_cast [Nat.cast_sub (hc _)]
  simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]

/-- Exact finite prefactors. Doubling the lower bound keeps every quantity
integral when the number of cells is odd. -/
theorem matchingWeight_bounds (x y : ℕ) [NeZero x] [NeZero y] (hx : 2 ≤ x) (hy : 2 ≤ y) :
    (x*y+2)*Nat.card (Colouring x y) ≤ 2*matchingWeight x y ∧
    matchingWeight x y ≤ (x*y)*Nat.card (Colouring x y) := by
  classical
  rw [matchingWeight, honeycomb_matching_identity x y hx hy]
  simp only [Finset.mul_sum, ← Nat.mul_assoc]
  constructor
  · apply Finset.sum_le_sum
    intro M _
    apply Nat.mul_le_mul_right
    have := honeycomb_cycle_bound x y hx hy M
    omega
  · apply Finset.sum_le_sum
    intro M _
    apply Nat.mul_le_mul_right
    have h : 0 < cycleCount M := Nat.card_pos
    omega

theorem labelled_count_pos (x y : ℕ) [NeZero x] [NeZero y] :
    0 < Nat.card (Colouring x y) :=
  Nat.card_pos_iff.mpr ⟨⟨Prod.snd,fun _ _ _ h => h⟩,inferInstance⟩

end Baxter.XYZ
