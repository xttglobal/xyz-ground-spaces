/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeScalarCellWeights
import Baxter.XYZKagomeScalarSquare
import Baxter.XYZKagomeTwistedSquare

/-! Support of the physical scalar and its two exterior insertion
homotopies in the additional spin line on every cubical cell. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {n k x y : ℕ} (e : Fin n ≃ Edge x y) (index : Fin k ≃ PhysicalRowIndex x y)

variable [NeZero x] [NeZero y]

theorem physical_scalar_homotopies [Fact (1<x)] [Fact (1<y)] (z : ℝ) (hz : 0<z) (h1 : z<1)
    (l : Covector x y) (hl : Collision.normalizedRestriction x y z l=0) :
    ∃ p q : Fin k → TorusAlgebra n,(∑ i,p i*rawRows e index z i)=finiteScalar e l ∧
      (∑ i,q i*rawRows e index z i)=finiteScalar e l ∧ ∀ c v a,rawAllowed e index c v →
        twistedSquareAllowed e index (fun _ => 1) c
          (finiteScalar e l • v,rawScalarHom p v,rawScalarHom q v,rawScalarHom q a-rawScalarHom p a) := by
  obtain ⟨p,q,hp,hq⟩ := scalar_homotopy_coefficients e index z hz h1 l hl
  refine ⟨finiteHomCoefficient e index p,reciprocalHomCoefficient e index q,hp,hq,?_⟩
  intro c v a hv
  have scalar : (finiteScalar e l).coeff∈cellLaurent (fun _ => 1) (List.ofFn c) := by
    apply both_chart_regular
    · exact finite_refined_regular e _ c
    · rw [reciprocal_scalar_symbol]
      exact reciprocal_refined_regular e _ c
  refine ⟨?_,?_,?_,fun _ => torus_refined_regular _ _⟩
  · intro S
    change (finiteScalar e l*v S).coeff∈_
    rw [mul_comm]
    exact cellLaurent_mul _ _ c (v S) _ (hv S) scalar
  · apply chart_homotopy_regular e index _ _ _ v (rawSupport_le e index (principal_refines false c) hv)
    intro i
    simpa only [Bool.false_eq_true,if_false,show spinCharacter (0:LaurentIndex n)=1 from rfl,one_mul,
      finiteHomCoefficient] using chart_weight_regular e false c (homotopyWeight e index i) (p (index i))
  · apply chart_homotopy_regular e index _ _ _ v (rawSupport_le e index (principal_refines true c) hv)
    intro i
    exact chart_weight_regular e true c (homotopyWeight e index i) (q (index i))

end Baxter.XYZ.Cech
