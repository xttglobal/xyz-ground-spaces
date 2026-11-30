/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeAmbientRepresentative
import Baxter.XYZKagomeCubicalRegularity

noncomputable section
namespace Baxter.XYZ.Collision
open Cech Honeycomb

variable {n k x y : ℕ} [NeZero x] [NeZero y] [Fact (1<x)] [Fact (1<y)]
variable (e : Fin n ≃ Edge x y) (index : Fin k ≃ PhysicalRowIndex x y)

/-- The finite residues of a homogeneous physical total cycle
realize every tuple satisfying the Taylor conditions at the collisions. -/
theorem normalized_ambient_cycle {z : ℝ} (hz : 0<z) (h1 : z<1) {a : Fin 4 → ℂ}
    (ha : Function.Injective a) (A : ∀ i,Arc z (a i)) (l : Normalized x y z)
    (hl : l∈LinearMap.ker (obstructionMap x y z hz A)) :
    ∃ u : (physicalColumns e index (z:ℂ)).totalCycles 0,∀ c : Pinned x y,
      Ideal.Quotient.mk (componentIdeal (z:ℂ) false c) (finiteRead e index (z:ℂ) u.val) =
      Ideal.Quotient.mk (componentIdeal (z:ℂ) false c) (componentSection false (l c)) := by
  obtain ⟨v,hd,hc,_,reg,ext,hv⟩ := normalized_square_input e index hz h1 ha A l hl
  have hsq : (z:ℂ)^2≠1 := by
    have h : z^2≠1 := by nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+z by linarith)]
    exact_mod_cast h
  obtain ⟨w,hw,dw⟩ := physical_square_primitive e index (z:ℂ) hsq v reg hd hc
  exact raw_primitive_ambient e index l w v hw dw (fun c => (ext c).1) hv

end Baxter.XYZ.Collision
