/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeNegativeRawCycle
import Baxter.XYZKagomeNegativeTorusBoundary

/-! The restriction of a complementary homogeneous class to the common torus
has a primitive in the cubical complex with the physical rows. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {n k x y : ℕ} [NeZero x] [NeZero y] [Fact (1<x)] [Fact (1<y)]
variable (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool)

theorem negative_torus_primitive (z : ℝ) (hz : 0<z) (h1 : z<1)
    (v : (physicalColumns e index (z:ℂ)).totalCycles (-(x*y:ℕ):ℤ)) :
    ∃ a : SpinCell → RawArray n k,∀ c,c.length=n →
      cubicalTotal (rawLinear e index z) rawSign a c=cycleArray e index z v c := by
  obtain ⟨b,hb⟩ := negative_torus_boundary e index z hz h1 v
  apply torus_primitive_of_vertex (rawLinear e index z) rawSign (rawLinear_anti e index z) rawSign_involution
    n _ (cycleArray_closed e index z v) b
  rw [rawLinear_apply,negativeArray_vertex,hb]
  simp [vertexCell]

end Baxter.XYZ.Cech
