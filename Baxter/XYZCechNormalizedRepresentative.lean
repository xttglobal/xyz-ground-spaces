/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechFiniteRepresentative
import Baxter.XYZKagomeNormalizationRecovery

noncomputable section
namespace Baxter.XYZ.Collision
open Cech Honeycomb

variable {n k x y : ℕ} [NeZero x] [NeZero y] {z : ℝ}
variable (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool)

/-- An ambient homogeneous total cycle with the prescribed finite component
polynomials gives a physical covector recovering the entire normalized tuple. -/
theorem normalized_of_ambient_cycle (hx : 2 ≤ x) (hy : 2 ≤ y) (l : Normalized x y z)
    (u : (physicalColumns e index (z:ℂ)).totalCycles 0)
    (h : ∀ c : Pinned x y, Ideal.Quotient.mk (componentIdeal (z:ℂ) false c)
      (finiteRead e index (z:ℂ) u.val) =
      Ideal.Quotient.mk (componentIdeal (z:ℂ) false c) (componentSection false (l c))) :
    ∃ f : Covector x y, groundEdge e index z f = Submodule.Quotient.mk u ∧
      normalizedRestriction x y z f = l := by
  obtain ⟨f,hf,hc⟩ := finite_physicalRepresentative e index z hx hy u
  exact ⟨f,hf,finite_representative_recovers_normalized l f _ h hc⟩

end Baxter.XYZ.Collision
