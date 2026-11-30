/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCechAdjoint

/-! Identification of the residue-dual columns with the physical
complementary line bundle by exponent reversal. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {n : ℕ}

def negativeTwist (d : LaurentIndex n) : LaurentIndex n := fun i => -2-d i

def reversedIndex : LaurentIndex n ≃ LaurentIndex n where
  toFun k i := -1-k i
  invFun k i := -1-k i
  left_inv k := by funext i; ring
  right_inv k := by funext i; ring

private theorem dualAxes (d k : LaurentIndex n) :
    axesAt (negativeTwist d) (reversedIndex.symm k)=(axesAt d k).map Axis.dual := by
  simp [axesAt,List.map_ofFn,Function.comp_def,negativeTwist,reversedIndex,Axis.dual]

private def castCube {as bs : List Axis} (eq : as=bs) : (monomialCube as).space ≃ₗ[ℂ] (monomialCube bs).space :=
  eq ▸ LinearEquiv.refl _ _

private theorem castCube_read {as bs : List Axis} (eq : as=bs) (cell : List (Option Bool))
    (v : (monomialCube as).space) : chartCoefficient bs cell (castCube eq v)=chartCoefficient as cell v := by
  subst bs
  rfl

private theorem castCube_d {as bs : List Axis} (eq : as=bs) (v : (monomialCube as).space) :
    (monomialCube bs).D (castCube eq v)=castCube eq ((monomialCube as).D v) := by subst bs; rfl

private theorem castCube_sign {as bs : List Axis} (eq : as=bs) (v : (monomialCube as).space) :
    (monomialCube bs).sign (castCube eq v)=castCube eq ((monomialCube as).sign v) := by subst bs; rfl

def residueReindex (d : LaurentIndex n) : (laurentColumn (negativeTwist d)).space ≃ₗ[ℂ] (dualColumn d).space :=
  (DFinsupp.domLCongr (R:=ℂ) (M:=fun k => (monomialCube (axesAt (negativeTwist d) k)).space)
    reversedIndex).trans (DFinsupp.mapRange.linearEquiv fun k => castCube (dualAxes d k))

theorem residueReindex_read (d k : LaurentIndex n) (v : (laurentColumn (negativeTwist d)).space) (cell) :
    chartCoefficient ((axesAt d k).map Axis.dual) cell (residueReindex d v k) =
      sample (negativeTwist d) cell v (reversedIndex.symm k) := castCube_read _ _ _

def residueChartMap (d : LaurentIndex n) : ChartMap (laurentColumn (negativeTwist d)) (dualColumn d) where
  map := (residueReindex d).toLinearMap
  chain v := DFinsupp.ext (fun k => castCube_d (dualAxes d k) (v (reversedIndex.symm k)))
  signed v := DFinsupp.ext (fun k => castCube_sign (dualAxes d k) (v (reversedIndex.symm k)))

private theorem complementary_width (d : LaurentIndex n) (s : Fin n → ℕ) :
    negativeTwist d=addPowers (negativeTwist (addPowers d s)) s := by
  funext i
  simp only [negativeTwist,addPowers]
  ring

/-- Moving the complementary exponent and then applying the ordinary
negative physical row gives the same cochain as transposing that row. -/
theorem physical_transpose_is_row {x y : ℕ} (e : Fin n ≃ Edge x y) (z : ℂ) (d : LaurentIndex n)
    (v : Cell x y × Bool) (p : Bool) (w : (laurentColumn (negativeTwist (addPowers d (rowWidth e v)))).space) :
    transposePhysicalRow e z d v p (residueReindex _ w) =
      residueReindex d (rowBetween e z v p _ _ (complementary_width d _) w) := by
  apply DFinsupp.ext
  intro k
  apply chartCoefficient_ext
  intro cell
  rw [residueReindex_read,sample_rowBetween]
  simp only [transposePhysicalRow,LinearMap.sum_apply,LinearMap.smul_apply,
    DFinsupp.finsetSum_apply,DFinsupp.smul_apply,map_sum,map_smul]
  rw [equation_coeff]
  apply Finset.sum_congr rfl
  intro j _
  have ht := transposeMonomial_read d k _ _ (rowPower_le e v j) (residueReindex _ w) cell
  rw [residueReindex_read] at ht
  have he : reversedIndex.symm (addPowers k (rowPower e v j)) =
      reversedIndex.symm k-faceExponent (numberedFace e v) j := by
    rw [←rowPower_exponent e v j]
    funext i
    change -1-(k i+(rowPower e v j i:ℤ))=(-1-k i)-(rowPower e v j i:ℤ)
    ring
  rw [he] at ht
  exact congrArg (rows z p j * ·) ht

end Baxter.XYZ.Cech
