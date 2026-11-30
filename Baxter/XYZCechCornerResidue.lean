/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeSubsetResidue
import Baxter.XYZCechZeroComparison
import Baxter.XYZKagomeRefinementCells
import Baxter.XYZKagomeCechCellGrading

noncomputable section
namespace Baxter.XYZ.Cech

variable {n : ℕ}

private theorem sign_grade_zero (as : List Axis) (v : (monomialCube as).space) (h : v∈cubeGrade as 0) :
    (monomialCube as).sign v=v := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨hl,hr,ho⟩ := h
    have H : v.val.2.2=0 := by simpa [cubeGrade_bounds _ (-1) (Or.inl (by decide))] using ho
    apply Subtype.ext
    exact Prod.ext (ih _ hl) (Prod.ext (ih _ hr) (by change -((monomialCube as).sign v.val.2.2)=v.val.2.2; simp [H]))

private theorem cubeTrace_zero_top (as : List Axis) (v : (monomialCube as).space)
    (h : v∈cubeGrade as 0) (w : (monomialCube (as.map Axis.dual)).space) :
    cubeTrace as v w = chartCoefficient as (List.replicate as.length (some false)) v *
      chartCoefficient (as.map Axis.dual) (List.replicate as.length none) w := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨hl,_,ho⟩ := h
    have H : v.val.2.2=0 := by simpa [cubeGrade_bounds _ (-1) (Or.inl (by decide))] using ho
    rw [List.length_cons,List.replicate_succ,List.replicate_succ]
    change cubeTrace as ((monomialCube as).sign v.val.1) w.val.2.2 + cubeTrace as v.val.2.2 w.val.2.1=_
    rw [sign_grade_zero _ _ hl,H,map_zero,LinearMap.zero_apply,add_zero]
    exact ih _ hl _

def cornerResidue (g : Laurent (Fin n)) : Laurent (Fin n) →ₗ[ℂ] ℂ :=
  Finsupp.lsum ℂ (fun m => LinearMap.toSpanSingleton ℂ ℂ (g (reversedIndex.symm m)))

theorem cornerResidue_single (g : Laurent (Fin n)) (m : LaurentIndex n) (r : ℂ) :
    cornerResidue g (Finsupp.single m r)=r*g (reversedIndex.symm m) := by simp [cornerResidue]

theorem cornerResidue_product (f g : Laurent (Fin n)) :
    cornerResidue g f =
      (((AddMonoidAlgebra.coeffLinearEquiv ℂ).symm f * (AddMonoidAlgebra.coeffLinearEquiv ℂ).symm g : TorusAlgebra n).coeff (fun _ => -1)) := by
  classical
  induction f using Finsupp.induction with
  | zero => simp
  | single_add m r f _ _ ih =>
    rw [map_add,cornerResidue_single,map_add,add_mul,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,←ih]
    congr 1
    change _ = (AddMonoidAlgebra.single m r * _).coeff _
    rw [AddMonoidAlgebra.coeff_single_mul_apply]
    congr 2
    funext i
    change -1-m i= -m i+(-1)
    ring

private theorem sample_one_block (d m : LaurentIndex n) (cell : SpinCell)
    (v : (monomialCube (axesAt d m)).space) :
    sample d cell (DFinsupp.single m v)=Finsupp.single m (chartCoefficient (axesAt d m) cell v) := by
  classical
  ext j
  by_cases h : j=m
  · subst j; change chartCoefficient _ _ ((DFinsupp.single m v : (laurentColumn d).space) m)=_; simp
  · change chartCoefficient _ _ ((DFinsupp.single m v : (laurentColumn d).space) j)=_
    simp [DFinsupp.single_eq_of_ne h,Finsupp.single_eq_of_ne h]

theorem spinColumnPair_zero_top (d q : LaurentIndex n) (hq : q=negativeTwist d)
    (v : (laurentColumn d).space) (h : v∈laurentGrade d 0) (w : (laurentColumn q).space) :
    spinColumnPair d q hq v w =
      cornerResidue (sample q (List.replicate n none) w) (zeroSample d v) := by
  classical
  subst q
  let L := (LinearMap.applyₗ (R:=ℂ) (M₂:=ℂ) (residueReindex d w)).comp (columnResidue d)
  let R := (cornerResidue (sample (negativeTwist d) (List.replicate n none) w)).comp (zeroSample d)
  change L v=R v
  have hs (m : LaurentIndex n) : L (DFinsupp.single m (v m))=R (DFinsupp.single m (v m)) := by
    change columnResidue d (DFinsupp.single m (v m)) (residueReindex d w) =
      cornerResidue _ (sample _ _ (DFinsupp.single m (v m)))
    rw [columnResidue_single,cubeTrace_zero_top _ _ (h m),sample_one_block,cornerResidue_single]
    rw [residueReindex_read]
    simp [axesAt]
  have e : (∑ m ∈ v.support,DFinsupp.single m (v m))=v := DFinsupp.sum_single
  rw [←e,map_sum,map_sum]
  exact Finset.sum_congr rfl (fun m _ => hs m)

theorem laurent_sign_zero (d : LaurentIndex n) (a : (laurentColumn d).space) (ha : a∈laurentGrade d 0)
    (p : ℕ) : ((laurentColumn d).sign^p) a=a := by
  have h : (laurentColumn d).sign a=a := DFinsupp.ext (fun m => sign_grade_zero _ _ (ha m))
  induction p with
  | zero => rfl
  | succ p ih => rw [pow_succ,Module.End.mul_apply,h,ih]

end Baxter.XYZ.Cech
