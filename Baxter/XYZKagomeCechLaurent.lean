/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCechTrace
import Baxter.XYZKagomeOverlapPairing
import Baxter.XYZCechLaurent
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Data.Finsupp.ToDFinsupp
import Mathlib.Data.List.OfFn

/-! Finite Laurent sums on the affine product cover. A homogeneous
monomial translates its exponent and simultaneously enlarges each affine
chart window by the appropriate spin degree. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {ι : Type}

abbrev sumBlock (C : ι → DifferentialBlock) : DifferentialBlock where
  space := ModuleCat.of ℂ (Π₀ i, (C i).space)
  D := DFinsupp.mapRange.linearMap (fun i => (C i).D)
  sign := DFinsupp.mapRange.linearMap (fun i => (C i).sign)
  square v := by
    apply DFinsupp.ext
    intro i
    exact (C i).square (v i)
  invol v := by
    apply DFinsupp.ext
    intro i
    exact (C i).invol (v i)
  anti v := by
    apply DFinsupp.ext
    intro i
    exact (C i).anti (v i)

variable {n : ℕ}

abbrev LaurentIndex (n : ℕ) := Fin n → ℤ

def axesAt (d k : LaurentIndex n) : List Axis := List.ofFn (fun i => ⟨d i,k i⟩)
abbrev laurentColumn (d : LaurentIndex n) := sumBlock (fun k => monomialCube (axesAt d k))

/-- The residue test pairs each exponent with its unique complementary
exponent `-1-k` in the complementary spin degrees. -/
abbrev dualColumn (d : LaurentIndex n) :=
  sumBlock (fun k => monomialCube ((axesAt d k).map Axis.dual))

def columnResidue (d : LaurentIndex n) :
    (laurentColumn d).space →ₗ[ℂ] (dualColumn d).space →ₗ[ℂ] ℂ := by
  classical
  exact DFinsupp.lsum ℂ (fun k =>
    (DFinsupp.lapply (R:=ℂ) (M:=fun k => (monomialCube ((axesAt d k).map Axis.dual)).space) k).dualMap.comp
      (cubeTrace (axesAt d k)))

theorem columnResidue_single (d k : LaurentIndex n)
    (v : (monomialCube (axesAt d k)).space) (w : (dualColumn d).space) :
    columnResidue d (DFinsupp.single k v) w = cubeTrace (axesAt d k) v (w k) := by
  classical
  rw [columnResidue,DFinsupp.lsum_single]
  rfl

theorem columnD_single (d k : LaurentIndex n) (v : (monomialCube (axesAt d k)).space) :
    (laurentColumn d).D (DFinsupp.single k v) = DFinsupp.single k ((monomialCube (axesAt d k)).D v) := by
  exact DFinsupp.mapRange_single (hf:=fun j => map_zero (monomialCube (axesAt d j)).D)

theorem columnResidue_stokes (d : LaurentIndex n) (v : (laurentColumn d).space)
    (w : (dualColumn d).space) : columnResidue d ((laurentColumn d).D v) w +
      columnResidue d ((laurentColumn d).sign v) ((dualColumn d).D w) = 0 := by
  classical
  induction v using DFinsupp.induction with
  | h0 => simp
  | ha i x v _ _ ih =>
    rw [map_add,map_add,LinearMap.add_apply,map_add,map_add,LinearMap.add_apply]
    have hs := cubeTrace_stokes (axesAt d i) x (w i)
    have hD : (laurentColumn d).D (DFinsupp.single i x) =
        DFinsupp.single i ((monomialCube (axesAt d i)).D x) := by
      exact columnD_single d i x
    have hS : (laurentColumn d).sign (DFinsupp.single i x) =
        DFinsupp.single i ((monomialCube (axesAt d i)).sign x) := by
      exact DFinsupp.mapRange_single (hf:=fun j => map_zero (monomialCube (axesAt d j)).sign)
    rw [hD,hS,columnResidue_single,columnResidue_single]
    rw [show ((dualColumn d).D w) i=(monomialCube ((axesAt d i).map Axis.dual)).D (w i) from rfl]
    linear_combination hs + ih

def axisShifts (d k : LaurentIndex n) (w p : Fin n → ℕ) (hp : ∀ i,p i ≤ w i) : List AxisShift :=
  List.ofFn (fun i => ⟨⟨d i,k i⟩,w i,p i,hp i⟩)

theorem shift_source (d k : LaurentIndex n) (w p : Fin n → ℕ) (hp : ∀ i,p i ≤ w i) :
    (axisShifts d k w p hp).map AxisShift.source = axesAt d k := by
  simp [axisShifts,axesAt,List.map_ofFn,Function.comp_def]

def addPowers (d : LaurentIndex n) (p : Fin n → ℕ) : LaurentIndex n := fun i => d i + p i

theorem shift_dest (d k : LaurentIndex n) (w p : Fin n → ℕ) (hp : ∀ i,p i ≤ w i) :
    (axisShifts d k w p hp).map AxisShift.dest = axesAt (addPowers d w) (addPowers k p) := by
  simp [axisShifts,axesAt,AxisShift.dest,addPowers,List.map_ofFn,Function.comp_def]

structure ChartShift (as bs : List Axis) extends ChartMap (monomialCube as) (monomialCube bs) where
  coefficient (cell) (v) : chartCoefficient bs cell (map v) = chartCoefficient as cell v

def shiftCoefficient (d k : LaurentIndex n) (w p : Fin n → ℕ) (hp : ∀ i,p i ≤ w i) :
    ChartShift (axesAt d k) (axesAt (addPowers d w) (addPowers k p)) := by
  let ss := axisShifts d k w p hp
  let M : ChartShift (ss.map AxisShift.source) (ss.map AxisShift.dest) :=
    ⟨⟨translateCube ss, translateCube_chain ss, translateCube_sign ss⟩,chartCoefficient_translate ss⟩
  simpa only [ss,shift_source,shift_dest] using M

def multiplyMonomial (d : LaurentIndex n) (w p : Fin n → ℕ) (hp : ∀ i,p i ≤ w i) :
    (laurentColumn d).space →ₗ[ℂ] (laurentColumn (addPowers d w)).space := by
  classical
  exact DFinsupp.lsum ℂ (fun k =>
    (DFinsupp.lsingle (R:=ℂ) (addPowers k p)).comp (shiftCoefficient d k w p hp).map)

theorem multiplyMonomial_single (d k : LaurentIndex n) (w p : Fin n → ℕ) (hp : ∀ i,p i ≤ w i)
    (v : (monomialCube (axesAt d k)).space) :
    multiplyMonomial d w p hp (DFinsupp.single k v) =
      DFinsupp.single (addPowers k p) ((shiftCoefficient d k w p hp).map v) := by
  classical
  rw [multiplyMonomial,DFinsupp.lsum_single]
  rfl

theorem multiplyMonomial_chain (d : LaurentIndex n) (w p : Fin n → ℕ) (hp : ∀ i,p i ≤ w i)
    (v : (laurentColumn d).space) :
    (laurentColumn (addPowers d w)).D (multiplyMonomial d w p hp v) =
      multiplyMonomial d w p hp ((laurentColumn d).D v) := by
  classical
  apply LinearMap.congr_fun (x:=v)
    (f := (laurentColumn (addPowers d w)).D.comp (multiplyMonomial d w p hp))
    (g := (multiplyMonomial d w p hp).comp (laurentColumn d).D)
  apply DFinsupp.lhom_ext
  intro k a
  change (laurentColumn (addPowers d w)).D (multiplyMonomial d w p hp (DFinsupp.single k a)) =
    multiplyMonomial d w p hp ((laurentColumn d).D (DFinsupp.single k a))
  rw [multiplyMonomial_single d k w p hp a,columnD_single,columnD_single,multiplyMonomial_single,
    (shiftCoefficient d k w p hp).chain]

/-- Laurent polynomial on one product-chart intersection. These evaluations
jointly detect every coefficient of the full product-cover cochain. -/
def sample (d : LaurentIndex n) (cell : List (Option Bool)) :
    (laurentColumn d).space →ₗ[ℂ] Laurent (Fin n) where
  toFun v := (DFinsupp.mapRange.linearMap (fun k => chartCoefficient (axesAt d k) cell) v).toFinsupp
  map_add' a b := by ext k; exact map_add (chartCoefficient _ cell) _ _
  map_smul' r a := by ext k; exact map_smul (chartCoefficient _ cell) r _

theorem sample_ext {d : LaurentIndex n} {a b : (laurentColumn d).space}
    (h : ∀ cell, sample d cell a = sample d cell b) : a=b := by
  apply DFinsupp.ext
  intro k
  apply chartCoefficient_ext
  intro cell
  exact DFunLike.congr_fun (h cell) k

private theorem sample_single (d k : LaurentIndex n) (cell : List (Option Bool))
    (x : (monomialCube (axesAt d k)).space) :
    sample d cell (DFinsupp.single k x) = Finsupp.single k (chartCoefficient _ cell x) := by
  classical
  let f (j : LaurentIndex n) := chartCoefficient (axesAt d j) cell
  have H : DFinsupp.mapRange (fun j => f j) (fun j => map_zero (f j)) (DFinsupp.single k x) =
      DFinsupp.single k (f k x) := DFinsupp.mapRange_single
  exact (congrArg DFinsupp.toFinsupp H).trans (DFinsupp.toFinsupp_single k (f k x))

theorem sample_monomial (d : LaurentIndex n) (w p : Fin n → ℕ) (hp : ∀ i,p i ≤ w i)
    (cell : List (Option Bool)) (v : (laurentColumn d).space) :
    sample (addPowers d w) cell (multiplyMonomial d w p hp v) =
      translate (fun i => (p i : ℤ)) (sample d cell v) := by
  classical
  induction v using DFinsupp.induction with
  | h0 => simp
  | ha k a v _ _ ih =>
    simp only [map_add,ih,add_left_inj]
    rw [multiplyMonomial_single d k w p hp a,sample_single,sample_single,(shiftCoefficient d k w p hp).coefficient]
    rw [translate,Finsupp.domLCongr_single]
    rfl

end Baxter.XYZ.Cech
