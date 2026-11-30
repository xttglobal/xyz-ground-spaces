/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechGroundSurjectivity
import Baxter.XYZCechPhysicalInjection

noncomputable section
namespace Baxter.XYZ.Cech

variable {n k x y : ℕ} [NeZero x] [NeZero y]
variable (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool) (z : ℝ)

theorem groundEdge_kernel (hx : 2 ≤ x) (hy : 2 ≤ y) :
    LinearMap.ker (groundEdge e index z) = (kagomeGround x y z).dualAnnihilator := by
  let P := physicalColumns e index (z:ℂ)
  let E := edgeCoordinates e index z
  let A := edgeSymbol e index z
  rw [←physical_row_image e index z]
  ext l
  change P.physicalClass (E.symm l)=0 ↔ _
  rw [Columns.physicalClass_kernel P (physical_edge_injective e index (z:ℂ) hx hy)]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c.val,c.property,(congrArg A hc).trans (E.apply_symm_apply l)⟩
  · rintro ⟨c,hc,he⟩
    have c₁ : c ∈ P.verticalZero 1 := hc
    let b : P.verticalZero 0 := ⟨P.H 0 c,P.gh 0 0 c c₁.1,by
      change P.V 0 (P.H 0 c)=0
      rw [P.vh,show P.V 1 c=0 from c₁.2,map_zero,neg_zero]⟩
    have hb : b=E.symm l := E.injective (he.trans (E.apply_symm_apply l).symm)
    exact ⟨⟨c,hc⟩,congrArg Subtype.val hb⟩

/-- The total hypercohomology of all affine spin charts and all
labelled black/white forbidden rows is canonically the physical ground dual. -/
def totalGroundDual (hx : 2 ≤ x) (hy : 2 ≤ y) :
    (physicalColumns e index (z:ℂ)).totalCohomology 0 ≃ₗ[ℂ] Module.Dual ℂ (kagomeGround x y z) :=
  ((groundEdge e index z).quotKerEquivOfSurjective (groundEdge_onto e index z hx hy)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (groundEdge_kernel e index z hx hy)).trans
      (Subspace.quotAnnihilatorEquiv (kagomeGround x y z)))

end Baxter.XYZ.Cech
