/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

noncomputable section

namespace Baxter.XYZ

/-- Contract two spinors with the unnormalized singlet. -/
def singlet (a b : Bool → ℂ) : ℂ := a false * b true - a true * b false

private def minor (u : Fin 3 → Bool → ℂ) (a : Fin 3) : ℂ :=
  ![singlet (u 1) (u 2), singlet (u 2) (u 0), singlet (u 0) (u 1)] a

private def orient (a b : Fin 3) : ℂ := if a+1 = b then -1 else 1

private theorem local_singlets (u : Fin 3 → Bool → ℂ) (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    singlet (u a) (u c) = orient a b * minor u b ∧
    singlet (u b) (u c) = -orient a b * minor u a := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | contradiction |
      simp (config := {decide := true}) [minor, orient, singlet, Matrix.cons_val]
      ring!

/-- The local contraction identity in §6 on a whole even ring. Each face has two
ring sites and a tip. It holds for arbitrary representatives, including collisions. -/
theorem even_ring_singlet_contractions {ι : Type*} [Fintype ι] (next : Equiv.Perm ι)
    (heven : Even (Fintype.card ι)) (u : Fin 3 → Bool → ℂ) (r t : ι → Fin 3)
    (hr : ∀ i, r i ≠ r (next i)) (ht : ∀ i, r i ≠ t i)
    (ht' : ∀ i, r (next i) ≠ t i) :
    (∏ i, singlet (u (r i)) (u (t i))) =
      ∏ i, singlet (u (r (next i))) (u (t i)) := by
  have h := fun i => local_singlets u _ _ _ (hr i) (ht i) (ht' i)
  simp_rw [fun i => (h i).1, fun i => (h i).2, Finset.prod_mul_distrib,
    Finset.prod_neg, Finset.card_univ, heven.neg_one_pow, one_mul]
  exact congrArg (_ * ·) (Equiv.prod_comp next (fun i => minor u (r i)))

/-- Difference of the two six-singlet overlaps on an embedded hexagon, in
cyclic order. No division by a spinor determinant is required. -/
theorem hexagon_defect_on_products (u : Fin 3 → Bool → ℂ) (r t : Fin 6 → Fin 3)
    (hr : ∀ i, r i ≠ r (i+1)) (ht : ∀ i, r i ≠ t i)
    (ht' : ∀ i, r (i+1) ≠ t i) :
    (∏ i, singlet (u (r i)) (u (t i))) -
      (∏ i, singlet (u (r (i+1))) (u (t i))) = 0 := by
  exact sub_eq_zero.mpr (even_ring_singlet_contractions (Equiv.addRight (1 : Fin 6))
    (by decide) u r t hr ht ht')

end Baxter.XYZ
