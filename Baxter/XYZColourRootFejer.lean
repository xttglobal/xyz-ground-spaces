/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! A nonnegative Toeplitz form has nonnegative absolutely convergent
Fourier density. We use real sine and cosine test vectors and finite
Cesàro averages to keep both the test and the conclusion over ℝ. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real Matrix Finset Filter
open scoped Topology

def cosineDensity (a : ℕ → ℝ) (t : ℝ) := a 0+2*∑' j : ℕ,a (j+1)*cos (2*((j:ℝ)+1)*t)

private theorem diagonal_count (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n,∑ j ∈ range n,f (Nat.dist i j))=
      ∑ i ∈ range n,(f 0+2*∑ j ∈ range i,f (j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have down : (∑ i ∈ range n,f (Nat.dist n i))=∑ j ∈ range n,f (j+1) := by
      rw [←sum_range_reflect (fun j => f (j+1)) n]
      apply sum_congr rfl
      intro i hi
      have h := mem_range.mp hi
      rw [Nat.dist_eq_sub_of_le_right h.le]
      congr 1
      omega
    have up : (∑ i ∈ range n,f (Nat.dist i n))=∑ j ∈ range n,f (j+1) := by
      simpa only [Nat.dist_comm n] using down
    simp only [sum_range_succ,sum_add_distrib,ih,up,down,Nat.dist_self]
    ring

theorem cosine_nonnegative {a : ℕ → ℝ}
    (hp : ∀ n,(Matrix.of fun i j : Fin n => a (Nat.dist i.val j.val)).PosSemidef)
    (hs : Summable (fun j => a (j+1))) (ha : ∀ m,0≤a m) (t : ℝ) : 0≤cosineDensity a t := by
  let f (m : ℕ) := a m*cos (2*(m:ℝ)*t)
  have toeplitz (n : ℕ) : 0≤∑ i ∈ range n,∑ j ∈ range n,f (Nat.dist i j) := by
    let M := Matrix.of fun i j : Fin n => a (Nat.dist i.val j.val)
    let u (i : Fin n) := cos (2*(i.val:ℝ)*t)
    let v (i : Fin n) := sin (2*(i.val:ℝ)*t)
    have H := add_nonneg ((hp n).dotProduct_mulVec_nonneg u) ((hp n).dotProduct_mulVec_nonneg v)
    change 0≤star u ⬝ᵥ M*ᵥu+star v ⬝ᵥ M*ᵥv at H
    simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,Finset.mul_sum,←Finset.sum_add_distrib] at H
    rw [←Fin.sum_univ_eq_sum_range]
    simp_rw [←Fin.sum_univ_eq_sum_range]
    apply H.trans_eq
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    have angle : cos (2*((Nat.dist i.val j.val : ℕ):ℝ)*t)=cos (2*(i.val:ℝ)*t-2*(j.val:ℝ)*t) := by
      rcases le_total i.val j.val with hi|hi
      · rw [Nat.dist_eq_sub_of_le hi,Nat.cast_sub hi,←cos_neg (2*(i.val:ℝ)*t-2*(j.val:ℝ)*t)]
        congr 1; ring
      · rw [Nat.dist_eq_sub_of_le_right hi,Nat.cast_sub hi]
        congr 1; ring
    simp only [f,angle,cos_sub,M,of_apply,u,v]
    ring
  have sm : Summable (fun j => f (j+1)) := by
    apply Summable.of_norm_bounded hs
    intro j
    simpa only [f,Real.norm_eq_abs,abs_mul,abs_of_nonneg (ha _)] using
      mul_le_mul_of_nonneg_left (abs_cos_le_one (2*((j+1:ℕ):ℝ)*t)) (ha (j+1)) |>.trans_eq (mul_one _)
  have lim := (sm.hasSum.tendsto_sum_nat.const_mul 2).const_add (f 0)
  have L := lim.cesaro
  have nn (n : ℕ) : 0≤(n:ℝ)⁻¹*∑ i ∈ range n,(f 0+2*∑ j ∈ range i,f (j+1)) := by
    rw [←diagonal_count]
    exact mul_nonneg (by positivity) (toeplitz n)
  simpa [cosineDensity,f] using ge_of_tendsto L (Eventually.of_forall nn)

end Baxter.XYZ.Honeycomb.Bethe
