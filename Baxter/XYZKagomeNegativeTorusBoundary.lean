/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeNegativePhysicalReduction
import Baxter.XYZKagomePhysicalChartBoundaries
import Baxter.XYZKagomeRawSquare

/-! Finite-chart and common-torus primitives of the exterior-degree
x*y component of a complementary physical total cycle. -/
noncomputable section
namespace Baxter.XYZ.Cech
open LocalKoszul

variable {n k x y : ℕ} [NeZero x] [NeZero y] [Fact (1<x)] [Fact (1<y)]
variable (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool)

/-- The simultaneous finite chart restriction of the complementary
total cocycle is a physical Koszul boundary, also through the collision locus. -/
theorem negative_finite_boundary (z : ℝ) (hz : 0<z) (h1 : z<1) {q : ℤ}
    (v : (physicalColumns e index (z:ℂ)).totalCycles q) :
    ∃ b : ExteriorArray k (ChartRing x y),arrayD (polynomialRows index z (fun _ => false)) b=
      vertexExterior e index false z (v.val (x*y)) := by
  have hm : 0<x*y := Nat.mul_pos (NeZero.pos x) (NeZero.pos y)
  obtain ⟨p,ep⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  apply physical_chart_boundary index z hz h1 false
  · rw [ep]; exact vertex_cycle e index false z v p
  · intro S
    by_cases hs : S.card=x*y
    · rw [ep]
      exact negative_physical_reduction e index z hz h1 v p S hs
    · have van : v.val (x*y) S=0 := ((v.property.1 _ S).2 hs)
      simp [vertexExterior,affineExterior,van]

/-- The raw Laurent coefficient on the finite vertex is a boundary
over the common torus, in the unchanged global signed row basis. -/
theorem negative_torus_boundary (z : ℝ) (hz : 0<z) (h1 : z<1) {q : ℤ}
    (v : (physicalColumns e index (z:ℂ)).totalCycles q) :
    ∃ b : RawArray n k,rawD e index z b=(fun S => (AddMonoidAlgebra.coeffLinearEquiv ℂ).symm
      (sample (spinTwist e index S) (vertexCell (List.replicate n false)) (v.val (x*y) S))) := by
  obtain ⟨a,ha⟩ := negative_finite_boundary e index z hz h1 v
  refine ⟨fun S => chartLaurentMap e false (a S),?_⟩
  have H := arrayD_map (chartLaurentMap e false).toRingHom (polynomialRows index z (fun _ => false)) a
  rw [ha] at H
  funext S
  refine (congrFun H S).symm.trans ?_
  rw [uniform_vertex_read e false]
  have eq : cellWeight (spinTwist e index S) (uniformCell false)=0 := by funext i; simp [cellWeight,uniformCell]
  rw [eq,show (AddMonoidAlgebra.single 0 (1:ℂ) : TorusAlgebra n)=1 from rfl,one_mul]
  rfl

end Baxter.XYZ.Cech
