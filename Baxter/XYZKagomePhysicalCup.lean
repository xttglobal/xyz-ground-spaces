/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeRestrictionForms
import Baxter.XYZKagomeAffineRows
import Mathlib.RingTheory.Localization.Away.Basic

/-! The two-open Čech--Koszul product for the physical honeycomb face equations.
Its reciprocal-chart restriction carries the transition monomial of the spin
line bundle and the inverse monomials of the individual face generators. -/
noncomputable section
open MvPolynomial
namespace Baxter.XYZ
open Cech Cech.WedgeBlock

variable (x y : ℕ) [NeZero x] [NeZero y]

abbrev PhysicalRowIndex := (Cell x y × Bool) × Bool
def rowList : List (PhysicalRowIndex x y) := Finset.univ.toList
def chartDenominator : ChartRing x y := ∏ e : Edge x y, X e
abbrev SpinOverlap := Localization.Away (chartDenominator x y)

def overlapX (e : Edge x y) : SpinOverlap x y :=
  algebraMap (ChartRing x y) _ (X e)

theorem overlapX_unit (e : Edge x y) : IsUnit (overlapX x y e) := by
  apply (IsLocalization.Away.algebraMap_isUnit_iff (S:=SpinOverlap x y)
    (x:=chartDenominator x y)).mpr
  refine ⟨1,?_⟩
  simpa [chartDenominator] using (Finset.dvd_prod_of_mem (fun e : Edge x y => (X e : ChartRing x y))
    (Finset.mem_univ e))

def inverseX (e : Edge x y) : SpinOverlap x y := ↑((overlapX_unit x y e).unit⁻¹)

theorem inverseX_mul (e : Edge x y) : inverseX x y e * overlapX x y e = 1 := by
  change (↑((overlapX_unit x y e).unit⁻¹) : SpinOverlap x y) * overlapX x y e = 1
  exact (congrArg (fun t => (↑((overlapX_unit x y e).unit⁻¹) : SpinOverlap x y)*t)
    (overlapX_unit x y e).unit_spec.symm).trans (Units.inv_mul _)

def finiteMap : ChartRing x y →ₐ[ℂ] SpinOverlap x y := aeval (overlapX x y)
def reciprocalMap : ChartRing x y →ₐ[ℂ] SpinOverlap x y := aeval (inverseX x y)

def rowAt (z : ℂ) (b : Bool) (u : PhysicalRowIndex x y) : ChartRing x y :=
  chartFaceRow z (fun _ => b) u.1 u.2

def rowOnOverlap (z : ℂ) (u : PhysicalRowIndex x y) : SpinOverlap x y :=
  finiteMap x y (rowAt x y z false u)

private def inverseFace (u : PhysicalRowIndex x y) : SpinOverlap x y :=
  let f := honeycombFace u.1
  inverseX x y (f 0) * inverseX x y (f 1) * inverseX x y (f 2)

private theorem reciprocalSite (e : Edge x y) (b : Bool) :
    reciprocalMap x y (chartSite (fun _ => true) e b) =
      inverseX x y e * finiteMap x y (chartSite (fun _ => false) e b) := by
  cases b <;> simp [chartSite,reciprocalMap,finiteMap,inverseX_mul]

private theorem reciprocalRow (z : ℂ) (u : PhysicalRowIndex x y) :
    reciprocalMap x y (rowAt x y z true u) = inverseFace x y u * rowOnOverlap x y z u := by
  simp only [rowAt,rowOnOverlap,chartFaceRow,map_sum,map_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [reciprocalSite,inverseFace]
  have hc (t : ℂ) : reciprocalMap x y (C t) = finiteMap x y (C t) := by
    simp [reciprocalMap,finiteMap]
  rw [hc]
  ring

def finiteWithForms (z : ℂ) := zeroRestrictionOn (finiteMap x y)
  (rowAt x y z false) (rowOnOverlap x y z) (fun _ => 1)
  (fun _ => (one_mul _).symm) (rowList x y)
def reciprocalWithForms (z : ℂ) := zeroRestrictionOn (reciprocalMap x y)
  (rowAt x y z true) (rowOnOverlap x y z) (inverseFace x y)
  (reciprocalRow x y z) (rowList x y)

def finiteRestriction (z : ℂ) := (finiteWithForms x y z).val
def reciprocalRestriction (z : ℂ) := (reciprocalWithForms x y z).val

/-- The tensor power of the all-ones spin line bundle on the two charts. -/
def physicalTwoOpen (z : ℂ) (power : ℕ) : TwoOpen where
  left := (chart ((rowList x y).map (rowAt x y z false))).wedge.block
  right := (chart ((rowList x y).map (rowAt x y z true))).wedge.block
  overlap := (chart ((rowList x y).map (rowOnOverlap x y z))).wedge.block
  restrictL := (finiteRestriction x y z).base
  restrictR := (reciprocalRestriction x y z).twist ((∏ e, overlapX x y e)^power)

def physicalTwoOpenProduct (z : ℂ) (p q : ℕ) :
    TwoOpenProduct (physicalTwoOpen x y z p) (physicalTwoOpen x y z q) (physicalTwoOpen x y z (p+q)) where
  left := (chart ((rowList x y).map (rowAt x y z false))).wedge.product
  right := (chart ((rowList x y).map (rowAt x y z true))).wedge.product
  intersection := (chart ((rowList x y).map (rowOnOverlap x y z))).wedge.product
  commL := (finiteRestriction x y z).wedge
  commR a b := by
    change ((reciprocalRestriction x y z).twist ((∏ e, overlapX x y e)^(p+q))).map _ = _
    rw [pow_add]
    exact (reciprocalRestriction x y z).twist_product _ _ a b

/-- In the physical Koszul complexes the wedge of two chartwise
boundaries is a global Čech--Koszul boundary. -/
theorem physical_cup_boundary (z : ℂ) (p q : ℕ) (a : (physicalTwoOpen x y z p).carrier)
    (b : (physicalTwoOpen x y z q).carrier)
    (ha : (physicalTwoOpen x y z p).totalD a=0) (hb : (physicalTwoOpen x y z q).totalD b=0)
    (la : (physicalTwoOpen x y z p).locallyExact a) (lb : (physicalTwoOpen x y z q).locallyExact b) :
    (physicalTwoOpenProduct x y z p q).cup a b ∈ (physicalTwoOpen x y z (p+q)).totalD.range :=
  (physicalTwoOpenProduct x y z p q).locally_exact_cup a b ha hb la lb

end Baxter.XYZ
