/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomePhysicalCup

/-! The local lift of a compatible pair of sections is a
Čech–Koszul degree-zero cocycle with exterior degree one on the overlap. -/
noncomputable section
open MvPolynomial
namespace Baxter.XYZ
open Cech Cech.WedgeBlock

variable (x y : ℕ) [NeZero x] [NeZero y]

def twoOpenRepresentative (z : ℂ) (f g : ChartRing x y) (p : PhysicalRowIndex x y → SpinOverlap x y) :
    (physicalTwoOpen x y z 1).carrier :=
  (zeroForm ((rowList x y).map (rowAt x y z false)) f,zeroForm ((rowList x y).map (rowAt x y z true)) g,
    oneForm (rowOnOverlap x y z) p (rowList x y))

theorem physical_twoOpen_section (z : ℂ) (f g : ChartRing x y)
    (agree : (∏ e,overlapX x y e)*reciprocalMap x y g-finiteMap x y f ∈
      (chartFaceIdeal z (fun _ : Edge x y => false)).map (finiteMap x y).toRingHom) :
    ∃ p, (physicalTwoOpen x y z 1).totalD (twoOpenRepresentative x y z f g p)=0 := by
  classical
  have eq : (chartFaceIdeal z (fun _ : Edge x y => false)).map (finiteMap x y).toRingHom =
      Ideal.span (Set.range (rowOnOverlap x y z)) := by
    rw [chartFaceIdeal,Ideal.map_span,←Set.range_comp]
    rfl
  rw [eq] at agree
  obtain ⟨p,hp⟩ := Ideal.mem_span_range_iff_exists_fun.mp agree
  refine ⟨p,Prod.ext (zeroForm_closed _ f) (Prod.ext (zeroForm_closed _ g) ?_)⟩
  let U := (rowList x y).map (rowOnOverlap x y z)
  let m := ∏ e,overlapX x y e
  let L := finiteWithForms x y z
  let F := reciprocalWithForms x y z
  change ((chart U).scalar (m^1)).act (F.val.base.map (zeroForm _ g))-
      L.val.base.map (zeroForm _ f)-(chart U).wedge.block.D (oneForm (rowOnOverlap x y z) p (rowList x y))=0
  rw [pow_one,F.property g,L.property f,zeroForm_scalar,oneForm_differential,←map_sub]
  have he : ((rowList x y).map (fun i => p i*rowOnOverlap x y z i)).sum=m*reciprocalMap x y g-finiteMap x y f := by
    rw [rowList,Finset.sum_map_toList]
    exact hp
  rw [he,sub_self]

end Baxter.XYZ
