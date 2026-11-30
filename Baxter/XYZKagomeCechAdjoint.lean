/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCechRows

/-! Transposition of the Laurent row multiplication on the
complementary residue columns, including its exponent reindexing. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {n : ℕ}

private theorem chartCoefficient_translateDual (ss : List AxisShift) (cell : List (Option Bool)) (v) :
    chartCoefficient ((ss.map AxisShift.source).map Axis.dual) cell (translateDual ss v) =
      chartCoefficient ((ss.map AxisShift.dest).map Axis.dual) cell v := by
  induction ss generalizing cell with
  | nil => rfl
  | cons s ss ih =>
    cases cell with
    | nil => rfl
    | cons i cell =>
      cases i with
      | none => exact ih cell _
      | some b => cases b <;> exact ih cell _

private structure PairedShift (as bs : List Axis) where
  forward : (monomialCube as).space →ₗ[ℂ] (monomialCube bs).space
  backward : (monomialCube (bs.map Axis.dual)).space →ₗ[ℂ] (monomialCube (as.map Axis.dual)).space
  forwards (cell v) : chartCoefficient bs cell (forward v)=chartCoefficient as cell v
  backwards (cell v) : chartCoefficient (as.map Axis.dual) cell (backward v)=
    chartCoefficient (bs.map Axis.dual) cell v
  pairs (v w) : cubeTrace bs (forward v) w=cubeTrace as v (backward w)

private def paired (d k : LaurentIndex n) (s p : Fin n → ℕ) (hp : ∀ i,p i≤s i) :
    PairedShift (axesAt d k) (axesAt (addPowers d s) (addPowers k p)) := by
  let S := axisShifts d k s p hp
  let m : PairedShift (S.map AxisShift.source) (S.map AxisShift.dest) :=
    ⟨translateCube S,translateDual S,chartCoefficient_translate S,chartCoefficient_translateDual S,
      cubeTrace_monomial_adjoint S⟩
  simpa only [S,shift_source,shift_dest] using m

private theorem paired_forward (d k : LaurentIndex n) (s p : Fin n → ℕ) (hp : ∀ i,p i≤s i) (v) :
    (paired d k s p hp).forward v=(shiftCoefficient d k s p hp).map v := by
  apply chartCoefficient_ext
  intro cell
  rw [(paired d k s p hp).forwards,(shiftCoefficient d k s p hp).coefficient]

private def movePower (p : Fin n → ℕ) : LaurentIndex n ≃ LaurentIndex n :=
  Equiv.addRight (fun i => (p i : ℤ))

def transposeMonomial (d : LaurentIndex n) (s p : Fin n → ℕ) (hp : ∀ i,p i≤s i) :
    (dualColumn (addPowers d s)).space →ₗ[ℂ] (dualColumn d).space :=
  let E := fun k => (monomialCube ((axesAt (addPowers d s) k).map Axis.dual)).space
  (DFinsupp.mapRange.linearMap (fun k => (paired d k s p hp).backward)).comp
    (DFinsupp.domLCongr (R:=ℂ) (M:=fun k => E k) (movePower p).symm).toLinearMap

theorem transposeMonomial_read (d k : LaurentIndex n) (s p : Fin n → ℕ) (hp : ∀ i,p i≤s i)
    (w : (dualColumn (addPowers d s)).space) (cell : List (Option Bool)) :
    chartCoefficient ((axesAt d k).map Axis.dual) cell (transposeMonomial d s p hp w k) =
      chartCoefficient ((axesAt (addPowers d s) (addPowers k p)).map Axis.dual) cell (w (addPowers k p)) :=
  (paired d k s p hp).backwards cell _

theorem column_monomial_adjoint (d : LaurentIndex n) (s p : Fin n → ℕ) (hp : ∀ i,p i≤s i)
    (v : (laurentColumn d).space) (w : (dualColumn (addPowers d s)).space) :
    columnResidue (addPowers d s) (multiplyMonomial d s p hp v) w =
      columnResidue d v (transposeMonomial d s p hp w) := by
  classical
  induction v using DFinsupp.induction with
  | h0 => simp
  | ha k a v _ _ ih =>
    simp only [map_add,LinearMap.add_apply,ih,add_left_inj]
    rw [multiplyMonomial_single,columnResidue_single,columnResidue_single,← paired_forward]
    exact (paired d k s p hp).pairs a (w (addPowers k p))

variable {x y : ℕ} (e : Fin n ≃ Edge x y)

def transposePhysicalRow (z : ℂ) (d : LaurentIndex n) (v : Cell x y × Bool) (p : Bool) :
    (dualColumn (addPowers d (rowWidth e v))).space →ₗ[ℂ] (dualColumn d).space :=
  ∑ j : Triple, rows z p j • transposeMonomial d (rowWidth e v) (rowPower e v j) (rowPower_le e v j)

theorem physical_row_adjoint (z : ℂ) (d : LaurentIndex n) (v : Cell x y × Bool) (p : Bool)
    (l : (laurentColumn d).space) (r : (dualColumn (addPowers d (rowWidth e v))).space) :
    columnResidue (addPowers d (rowWidth e v)) (physicalCechRow e z d v p l) r =
      columnResidue d l (transposePhysicalRow e z d v p r) := by
  simp only [physicalCechRow,transposePhysicalRow,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,
    map_smul]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (rows z p j • ·) (column_monomial_adjoint d _ _ (rowPower_le e v j) l r)

end Baxter.XYZ.Cech
