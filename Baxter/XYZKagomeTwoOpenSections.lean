/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomePhysicalAugmentation
import Baxter.XYZKagomeNormalizationOverlap
import Baxter.XYZKagomeReciprocalChartSections

/-! The two simultaneous opens realize the full normalized Taylor kernel
by closed physical Čech–Koszul cochains. -/
noncomputable section
namespace Baxter.XYZ.Collision
open Honeycomb

variable {x y : ℕ} [NeZero x] [NeZero y] [Fact (1<x)] [Fact (1<y)]
variable {z : ℝ} (hz : 0<z) (h1 : z<1) {a : Fin 4 → ℂ} (ha : Function.Injective a) (A : ∀ k,Arc z (a k))

include h1 ha in
theorem normalized_twoOpen_representatives (l : Normalized x y z)
    (hl : l∈LinearMap.ker (obstructionMap x y z hz A)) :
    ∃ (f g : ChartRing x y) (p : PhysicalRowIndex x y → SpinOverlap x y),
      (physicalTwoOpen x y (z:ℂ) 1).totalD (twoOpenRepresentative x y (z:ℂ) f g p)=0 ∧
      (∀ c : Pinned x y,Ideal.Quotient.mk (componentIdeal (z:ℂ) false c) f =
        Ideal.Quotient.mk (componentIdeal (z:ℂ) false c) (componentSection false (l c))) ∧
      (∀ c : Pinned x y,Ideal.Quotient.mk (componentIdeal (z:ℂ) true c) g =
        Ideal.Quotient.mk (componentIdeal (z:ℂ) true c) (componentSection true (l c))) := by
  obtain ⟨f,hf⟩ := finite_chart_sections hz h1 ha A l hl
  obtain ⟨g,hg⟩ := reciprocal_chart_sections hz h1 ha A l hl
  obtain ⟨p,hp⟩ := physical_twoOpen_section x y (z:ℂ) f g (chart_lifts_overlap hz h1 l f g hf hg)
  exact ⟨f,g,p,hp,hf,hg⟩

end Baxter.XYZ.Collision
