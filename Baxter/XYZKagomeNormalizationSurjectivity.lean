/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeNormalizedAmbient
import Baxter.XYZCechNormalizedRepresentative
import Baxter.XYZKagomeNormalizationPhysical
import Baxter.XYZMatchingCube

noncomputable section
namespace Baxter.XYZ.Collision
open Cech Honeycomb

variable {x y : ℕ} [NeZero x] [NeZero y]

/-- Every component tuple satisfying the collision jets is the restriction
of an ambient physical covector on the honeycomb torus. -/
theorem glued_realized (hx : 2≤x) (hy : 2≤y) (z : ℝ) (hz : 0<z) (h1 : z<1)
    (l : Normalized x y z) (hl : l∈gluedSections x y hx hy z hz h1) :
    ∃ f : Covector x y,normalizedRestriction x y z f=l := by
  classical
  letI : Fact (1<x) := ⟨hx⟩
  letI : Fact (1<y) := ⟨hy⟩
  let e := (Fintype.equivFin (Edge x y)).symm
  let index := (Fintype.equivFin (PhysicalRowIndex x y)).symm
  let A := atlas z hz h1
  obtain ⟨u,hu⟩ := normalized_ambient_cycle e index hz h1 A.injective A.arc l hl
  obtain ⟨f,_,hf⟩ := normalized_of_ambient_cycle e index hx hy l u hu
  exact ⟨f,hf⟩

theorem range_restriction_eq_glued (hx : 2≤x) (hy : 2≤y) (z : ℝ) (hz : 0<z) (h1 : z<1) :
    LinearMap.range (normalizedRestriction x y z)=gluedSections x y hx hy z hz h1 := by
  apply le_antisymm (range_restriction_le_glued x y hx hy z hz h1)
  intro l hl
  exact glued_realized hx hy z hz h1 l hl

theorem colouring_span_dimension (hx : 2≤x) (hy : 2≤y) (z : ℝ) (hz : 0<z) (h1 : z<1) :
    Module.finrank ℂ (kagomePhaseSpan x y z)=matchingWeight x y := by
  rw [←normalized_range_dimension (x:=x) (y:=y) z hz,range_restriction_eq_glued hx hy z hz h1,
    physical_glued_dimension]

theorem cube_colouring_span_dimension (z : ℝ) (hz : 0<z) (h1 : z<1) :
    Module.finrank ℂ (kagomePhaseSpan 2 2 z)=84 :=
  (colouring_span_dimension (x:=2) (y:=2) (by decide) (by decide) z hz h1).trans Cube.weight

end Baxter.XYZ.Collision
