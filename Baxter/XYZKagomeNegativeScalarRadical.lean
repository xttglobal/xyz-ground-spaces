/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeNegativeTorusPrimitive
import Baxter.XYZKagomeScalarSupport
import Baxter.XYZCechDoubledResidue
import Baxter.XYZCechGroundTrace

/-! Vanishing of the physical scalar residue against each homogeneous
complementary total cycle for a covector in the restriction kernel. -/
noncomputable section
namespace Baxter.XYZ
open Cech Collision Honeycomb

variable {n k x y : ℕ} [NeZero x] [NeZero y]
variable (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool)

theorem restriction_kernel_edge [Fact (1<x)] [Fact (1<y)] (z : ℝ) (hz : 0<z) (h1 : z<1)
    (l : Covector x y) (hl : normalizedRestriction x y z l=0) : groundEdge e index z l=0 := by
  obtain ⟨p,q,hp,hq,regular⟩ := physical_scalar_homotopies e index z hz h1 l hl
  apply groundEdge_zero_of_raw_residues e index z l
  intro v
  let V := cycleArray e index (z:ℂ) v
  obtain ⟨a,ha⟩ := negative_torus_primitive e index z hz h1 v
  let h := finiteScalar e l
  let B := fun t => (h • V t,rawScalarHom p (V t),rawScalarHom q (V t),rawScalarHom q (a t)-rawScalarHom p (a t))
  have neq : (z:ℂ)^2≠1 := by exact_mod_cast (show z^2≠1 by nlinarith)
  obtain ⟨w,hw,dw⟩ := twisted_square_primitive e index (z:ℂ) neq (fun _ => 1) B
    (fun c => regular _ _ _ (cycleArray_regular e index _ v c))
    (fun c hc => scalar_square_closed e index (z:ℂ) p q h hp hq V a c (cycleArray_closed e index _ v c hc) (ha c hc))
  have H := doubled_square_residue e index (z:ℂ) w hw
  rw [dw _ (by simp)] at H
  change (h*(AddMonoidAlgebra.coeffLinearEquiv ℂ).symm (sample _ (List.replicate n none)
    (v.val (Finset.univ : Finset (Fin k)).card Finset.univ))).coeff (fun _ => -1)=0 at H
  rw [Finset.card_fin k] at H
  exact H


end Baxter.XYZ
