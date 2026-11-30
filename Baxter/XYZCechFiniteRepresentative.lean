/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechFiniteBoundary
import Baxter.XYZCechGroundSurjectivity

noncomputable section
namespace Baxter.XYZ.Cech

variable {n k x y : ℕ} [NeZero x] [NeZero y]
variable (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool) (z : ℝ)

theorem finite_groundEdge (f : Covector x y) :
    chartAugmentation (fun _ => false) (spinSymbol f) =
      finiteRead e index (z:ℂ) (((physicalColumns e index (z:ℂ)).physicalCocycle
        ((edgeCoordinates e index z).symm f)).val) := by
  let P := physicalColumns e index (z:ℂ)
  let b := (edgeCoordinates e index z).symm f
  let A := nameLaurent e (zeroSample _ (b.val ∅))
  have hs : A ∈ Supported (closedBox (fun _ : Edge x y => 1)) := by
    apply (name_support e _ _).mpr
    have tw : spinTwist e index ∅ = (fun _ : Fin n => 1) := by funext i; simp [spinTwist]
    change zeroSample _ (b.val ∅) ∈ Supported (closedBox (fun _ : Fin n => 1))
    rw [←tw]
    exact zeroSample_support _ ⟨_,component_cycle e index (z:ℂ) b.val b.property.1 b.property.2 ∅⟩
  have he : physicalSymbol A = f := (edgeCoordinates e index z).apply_symm_apply f
  have h₀ : (P.physicalCocycle b).val 0=b.val := by simp [Columns.physicalCocycle,Columns.includeColumn]
  change _ = finitePolynomial (nameLaurent e (zeroSample _ ((P.physicalCocycle b).val 0 ∅)))
  rw [h₀,←he]
  exact finiteSymbol_chart ⟨A,hs⟩

/-- Every degree-zero physical total cycle is represented by a physical covector
whose finite restriction agrees with its finite chart component modulo all
the original black and white trilinears. -/
theorem finite_physicalRepresentative (hx : 2 ≤ x) (hy : 2 ≤ y)
    (u : (physicalColumns e index (z:ℂ)).totalCycles 0) :
    ∃ f : Covector x y, groundEdge e index z f = Submodule.Quotient.mk u ∧
      chartAugmentation (fun _ => false) (spinSymbol f) - finiteRead e index (z:ℂ) u.val ∈
        chartFaceIdeal (z:ℂ) (fun _ => false) := by
  obtain ⟨f,hf⟩ := groundEdge_onto e index z hx hy (Submodule.Quotient.mk u)
  refine ⟨f,hf,?_⟩
  rw [finite_groundEdge e index z f]
  exact finite_class_congruence e index (z:ℂ) _ u hf

end Baxter.XYZ.Cech
