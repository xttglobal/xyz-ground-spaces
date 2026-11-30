/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeNegativeScalarRadical
import Baxter.XYZCechGroundEdge
import Baxter.XYZKagomeNormalizationSurjectivity

/-! The ground-space annihilator, normalized restriction, and matching
formula on each finite honeycomb torus. -/
noncomputable section
namespace Baxter.XYZ
open Cech Collision Honeycomb

variable {n k x y : ℕ} [NeZero x] [NeZero y]
variable (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool)
include e index in
/-- For every finite honeycomb torus with both periods at least two, the
annihilator of all colouring products consists precisely of physical rows. -/
theorem physical_restriction_kernel (hx : 2≤x) (hy : 2≤y) (z : ℝ) (hz : 0<z) (h1 : z<1) :
    LinearMap.ker (normalizedRestriction x y z)=(kagomeGround x y z).dualAnnihilator := by
  letI : Fact (1<x) := ⟨hx⟩
  letI : Fact (1<y) := ⟨hy⟩
  apply le_antisymm
  · rw [←groundEdge_kernel e index z hx hy]
    intro l hl
    exact restriction_kernel_edge e index z hz h1 l hl
  · rw [normalizedRestriction_ker z hz]
    exact Subspace.dualAnnihilator_le_dualAnnihilator_iff.mpr (kagome_span_le_ground x y z)

theorem kagome_ground_eq_phase_span (hx : 2≤x) (hy : 2≤y) (z : ℝ) (hz : 0<z) (h1 : z<1) :
    kagomeGround x y z=kagomePhaseSpan x y z := by
  let e := (Fintype.equivFin (Edge x y)).symm
  let index := (Fintype.equivFin (PhysicalRowIndex x y)).symm
  apply Subspace.dualAnnihilator_inj.mp
  rw [←physical_restriction_kernel e index hx hy z hz h1,normalizedRestriction_ker z hz]

theorem kagome_ground_dimension (hx : 2≤x) (hy : 2≤y) (z : ℝ) (hz : 0<z) (h1 : z<1) :
    Module.finrank ℂ (kagomeGround x y z)=matchingWeight x y := by
  rw [kagome_ground_eq_phase_span hx hy z hz h1,colouring_span_dimension hx hy z hz h1]

theorem kagome_cube_ground_dimension (z : ℝ) (hz : 0<z) (h1 : z<1) :
    Module.finrank ℂ (kagomeGround 2 2 z)=84 :=
  (kagome_ground_dimension (x:=2) (y:=2) (by decide) (by decide) z hz h1).trans Cube.weight

end Baxter.XYZ
