/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeGroundExhaustion

/-! The finite kagome classification and the normalization isomorphism
on the physical covector quotient. -/
noncomputable section
namespace Baxter.XYZ
open Collision

/-- Theorem 1 on the normalized line `(1+z, 1-z, -(1-z²)/2)`, `0 < z < 1`: the colouring products
span the ground space, with the signed dimension count and the labelled count
(see `KagomeClassification`). -/
theorem kagome_classification : KagomeClassification := by
  classical
  intro x y _ _ hx hy z hz h1
  refine ⟨kagome_ground_eq_phase_span hx hy z hz h1,?_,honeycomb_matching_identity x y hx hy⟩
  rw [kagome_ground_dimension hx hy z hz h1,matchingWeight_eq x y hx hy]

namespace Collision
variable {x y : ℕ} [NeZero x] [NeZero y] (hx : 2≤x) (hy : 2≤y) (z : ℝ) (hz : 0<z) (h1 : z<1)

/-- Normalized restriction on physical covectors, modulo the span of
all black and white face relations. -/
def normalizedGroundQuotient :
    (Covector x y ⧸ (physicalRows x y z false ⊔ physicalRows x y z true)) ≃ₗ[ℂ]
      gluedSections x y hx hy z hz h1 := by
  have rows : physicalRows x y z false ⊔ physicalRows x y z true=
      LinearMap.ker (normalizedRestriction x y z) := by
    rw [normalizedRestriction_ker z hz,←kagome_ground_eq_phase_span hx hy z hz h1,kagomeGround_annihilator]
  exact (Submodule.quotEquivOfEq _ _ rows).trans ((normalizedRestriction x y z).quotKerEquivRange.trans
    (LinearEquiv.ofEq _ _ (range_restriction_eq_glued hx hy z hz h1)))

theorem normalizedGroundQuotient_mk (l : Covector x y) :
    (normalizedGroundQuotient hx hy z hz h1 (Submodule.Quotient.mk l)).val=normalizedRestriction x y z l :=
  rfl

/-- The dual ground space is canonically the space of
componentwise sections satisfying the collision jet conditions. -/
def groundNormalization :
    Module.Dual ℂ (kagomeGround x y z) ≃ₗ[ℂ] gluedSections x y hx hy z hz h1 :=
  (kagomeDualQuotient x y z).symm.trans (normalizedGroundQuotient hx hy z hz h1)

theorem groundNormalization_restrict (l : Covector x y) :
    (groundNormalization hx hy z hz h1 ((kagomeGround x y z).dualRestrict l)).val=normalizedRestriction x y z l := by
  have rep : kagomeDualQuotient x y z (Submodule.Quotient.mk l)=(kagomeGround x y z).dualRestrict l := by
    simp [kagomeDualQuotient]
  rw [←rep,groundNormalization,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,normalizedGroundQuotient_mk]

open Cech
variable {n k : ℕ} (e : Fin n ≃ Edge x y) (index : Fin k ≃ PhysicalRowIndex x y)

/-- Augmentation on degree-zero physical Čech–Koszul cohomology,
identified with the gluing conditions on the normalized components. -/
def totalNormalization :
    (physicalColumns e index (z:ℂ)).totalCohomology 0 ≃ₗ[ℂ] gluedSections x y hx hy z hz h1 :=
  (totalGroundDual e index z hx hy).trans (groundNormalization hx hy z hz h1)

theorem totalNormalization_edge (l : Covector x y) :
    (totalNormalization hx hy z hz h1 e index (groundEdge e index z l)).val=normalizedRestriction x y z l := by
  have edge : totalGroundDual e index z hx hy (groundEdge e index z l)=(kagomeGround x y z).dualRestrict l := by
    simp [totalGroundDual]
  rw [totalNormalization,LinearEquiv.trans_apply,edge,groundNormalization_restrict]

end Collision
end Baxter.XYZ
