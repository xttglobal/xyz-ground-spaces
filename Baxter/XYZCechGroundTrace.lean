/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechRawSymbol
import Baxter.XYZCechPhysicalTrace
import Baxter.XYZKagomeAmbientTracePerfect

noncomputable section
namespace Baxter.XYZ.Cech

variable {n k x y : ℕ} [NeZero x] [NeZero y] (e : Fin n ≃ Edge x y)
variable (index : Fin k ≃ (Cell x y × Bool) × Bool) (z : ℝ)

/-- Physical Serre duality at the edge. The canonical scalar from the
covector is multiplied on the common torus, and its all-overlap
residue is tested against homogeneous total cycles of degree minus xy. -/
theorem groundEdge_zero_of_raw_residues (l : Covector x y)
    (van : ∀ v : (physicalColumns e index (z:ℂ)).totalCycles (-(x*y:ℕ):ℤ),
      ((finiteLaurent e (chartAugmentation (fun _ => false) (spinSymbol l)) *
        (AddMonoidAlgebra.coeffLinearEquiv ℂ).symm (sample _ (List.replicate n none) (v.val k Finset.univ))).coeff
        (fun _ => -1))=0) : groundEdge e index z l=0 := by
  have nk := spin_count e
  have hk : k=4*(x*y) := by
    have H := Fintype.card_congr index
    simpa [Fintype.card_prod,ZMod.card,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using H
  have shift : (n:ℤ)-k= -(x*y:ℕ) := by omega
  let b := (edgeCoordinates e index z).symm l
  apply physicalClass_zero_from_complete_trace e index (z:ℂ) (ambientDualChain_complete e index (z:ℂ)) b
  intro w
  rw [cornerResidue_product,←edge_finiteLaurent e index z]
  let v : (physicalColumns e index (z:ℂ)).totalCycles (-(x*y:ℕ):ℤ) :=
    ⟨w.val,by rw [←shift]; exact w.property⟩
  exact van v

end Baxter.XYZ.Cech
