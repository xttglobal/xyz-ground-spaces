/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechColumnComponents
import Baxter.XYZCechSubsetProfile

noncomputable section
namespace Baxter.XYZ.Cech

variable {x y n k : ℕ} [NeZero x] [NeZero y]
variable (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool) (z : ℂ)

/-- Every component of a degree-zero physical total cocycle can be removed
in each positive exterior column other than the two all-gap sectors at 3xy. -/
theorem ordinary_lift_noncritical (p : ℕ) (hp : p ≠ 0) (hh : p ≠ 3*(x*y))
    (v : (physicalColumns e index z).C p) (hg : v ∈ (physicalColumns e index z).G p p)
    (hz : (physicalColumns e index z).V p v = 0) :
    (physicalColumns e index z).lifted p p v := by
  apply lift_components e index z p p v hg
  intro S hs
  have hcy := component_cycle e index z v hg hz S
  rw [← hs] at hcy ⊢
  exact ordinary_diagonal_acyclic e index S (hs ▸ hp) (hs ▸ hh) ⟨v S,hcy⟩

/-- The high incoming ordinary rows away from the two possible incidence
profiles have homogeneous primitives in the physical column. -/
theorem ordinary_lift_incoming_noncritical (hx : 2 ≤ x) (hy : 2 ≤ y) (p : ℕ)
    (h₁ : p ≠ 1) (h₂ : p ≠ 3*(x*y)+1) (h₃ : p+2 ≠ 3*(x*y))
    (v : (physicalColumns e index z).C p) (hg : v ∈ (physicalColumns e index z).G p ((p:ℤ)-1))
    (hz : (physicalColumns e index z).V p v = 0) :
    (physicalColumns e index z).lifted p ((p:ℤ)-1) v := by
  apply lift_components e index z p _ v hg
  intro S hs
  have hcy := component_cycle e index z v hg hz S
  rw [← hs] at hcy ⊢
  exact ordinary_incoming_acyclic e index hx hy S (hs ▸ h₁) (hs ▸ h₂) (hs ▸ h₃) ⟨v S,hcy⟩

end Baxter.XYZ.Cech
