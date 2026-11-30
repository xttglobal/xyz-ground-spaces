/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZMatchingWeight
import Mathlib.Data.Fintype.Perm

noncomputable section
open scoped Classical
namespace Baxter.XYZ.Honeycomb

variable {x y : ℕ} [NeZero x] [NeZero y]

/-- Fix the colour names by reading the three edges of the black face at the origin. -/
abbrev Pinned (x y : ℕ) := {c : Colouring x y // ∀ d, c.val (honeycombFace (0,false) d) = d}

def relabel (p : Equiv.Perm (Fin 3)) (c : Colouring x y) : Colouring x y :=
  ⟨fun e => p (c.val e),fun v => p.injective.comp (c.property v)⟩

private def atOrigin (c : Colouring x y) : Equiv.Perm (Fin 3) := Equiv.ofBijective
  (fun d => c.val (honeycombFace (0,false) d))
  ⟨c.property _,Finite.surjective_of_injective (c.property _)⟩

/-- Each colour orbit has a unique pinned representative. -/
def pinColours (x y : ℕ) [NeZero x] [NeZero y] :
    Colouring x y ≃ Pinned x y × Equiv.Perm (Fin 3) where
  toFun c := (⟨relabel (atOrigin c).symm c,fun d => (atOrigin c).symm_apply_apply d⟩,atOrigin c)
  invFun s := relabel s.2 s.1.val
  left_inv c := by apply Subtype.ext; funext e; exact (atOrigin c).apply_symm_apply _
  right_inv s := by
    obtain ⟨c,p⟩ := s
    have h : atOrigin (relabel p c.val) = p := by
      apply Equiv.ext
      intro d
      change p (c.val.val (honeycombFace (0,false) d)) = p d
      rw [c.property]
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      funext e
      change (atOrigin (relabel p c.val)).symm (p (c.val.val e)) = c.val.val e
      rw [h,p.symm_apply_apply]
    · exact h

theorem labelled_card_eq (x y : ℕ) [NeZero x] [NeZero y] :
    Nat.card (Colouring x y) = 6 * Nat.card (Pinned x y) := by
  rw [Nat.card_congr (pinColours x y), Nat.card_prod, Nat.card_eq_fintype_card (α := Equiv.Perm (Fin 3)),
    Fintype.card_perm, Fintype.card_fin]
  norm_num [Nat.factorial, Nat.mul_comm]

def colourClass (c : Colouring x y) (a : Fin 3) : Matching x y := matchingOf (relabel (Equiv.swap a 0) c)

/-- The three matchings on a normalized component and their four ramification
points require at most 6m−12 coefficients of Taylor data on that component. -/
theorem component_jet_budget (hx : 2 ≤ x) (hy : 2 ≤ y) (c : Colouring x y) :
    (∑ a : Fin 3, 4 * (cycleCount (colourClass c a)-1)) + 12 ≤ 6*(x*y) := by
  have bound (a : Fin 3) := honeycomb_cycle_bound x y hx hy (colourClass c a)
  have positive (a : Fin 3) : 0 < cycleCount (colourClass c a) := Nat.card_pos
  have h₀ := bound 0
  have h₁ := bound 1
  have h₂ := bound 2
  have p₀ := positive 0
  have p₁ := positive 1
  have p₂ := positive 2
  rw [Fin.sum_univ_three]
  omega

end Baxter.XYZ.Honeycomb
