/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeComponentExcision
import Baxter.XYZKagomeNormalizationTransition

noncomputable section
open scoped Classical
namespace Baxter.XYZ.Collision
open Honeycomb MvPolynomial

variable {x y : ℕ} [NeZero x] [NeZero y]

variable [Fact (1<x)] [Fact (1<y)]

/-- Polynomial representatives on the finite and reciprocal charts differ by
a physical face relation on their overlap after the spin-line transition.
Localization preserves the finite intersection of component ideals, and the
transition monomial has one factor for each physical edge. -/
theorem chart_lifts_overlap {z : ℝ} (hz : 0<z) (h1 : z<1) (l : Normalized x y z)
    (f g : ChartRing x y)
    (hf : ∀ c : Pinned x y, Ideal.Quotient.mk (componentIdeal (z:ℂ) false c) f =
      Ideal.Quotient.mk (componentIdeal (z:ℂ) false c) (componentSection false (l c)))
    (hg : ∀ c : Pinned x y, Ideal.Quotient.mk (componentIdeal (z:ℂ) true c) g =
      Ideal.Quotient.mk (componentIdeal (z:ℂ) true c) (componentSection true (l c))) :
    (∏ e,overlapX x y e)*reciprocalMap x y g - finiteMap x y f ∈
      (chartFaceIdeal (z:ℂ) (fun _ => false)).map (finiteMap x y).toRingHom := by
  rw [physicalChart_component_intersection z hz h1 false]
  exact chart_lifts_component_overlap l f g hf hg

end Baxter.XYZ.Collision
