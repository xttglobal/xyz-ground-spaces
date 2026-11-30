/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeArraySquare

/-! The degree-one exterior homotopy attached to a scalar row
expression, in the signed subset indexing used on every chart. -/
noncomputable section
namespace Baxter.XYZ.LocalKoszul

variable {k : ℕ} {R : Type*} [CommRing R]

def exteriorSign (S : Finset (Fin k)) (i : Fin k) : R := (-1:R)^(S.filter (· < i)).card

def insertGenerator (i : Fin k) (v : ExteriorArray k R) (S : Finset (Fin k)) : R :=
  if i∈S then exteriorSign (S.erase i) i*v (S.erase i) else 0

private theorem exteriorSign_square (S : Finset (Fin k)) (i : Fin k) :
    exteriorSign (R:=R) S i*exteriorSign S i=1 := by
  rw [exteriorSign,←mul_pow]; simp

private theorem exteriorSign_cross (S : Finset (Fin k)) {i j : Fin k} (hi : i∉S) (hj : j∉S) (ne : i≠j) :
    exteriorSign (R:=R) (insert i S) j*exteriorSign (insert j S) i+
      exteriorSign S i*exteriorSign S j=0 := by
  rcases lt_or_gt_of_ne ne with h|h
  · simp [exteriorSign,Finset.filter_insert,hi,h,not_lt.mpr h.le,pow_succ]; ring
  · simp [exteriorSign,Finset.filter_insert,hj,h,not_lt.mpr h.le,pow_succ]; ring

/-- The differential paired with exterior multiplication by the ith basis
vector is exactly multiplication by the ith original row. -/
theorem insertGenerator_homotopy (f : Fin k → R) (i : Fin k) (v : ExteriorArray k R) :
    arrayD f (insertGenerator i v)+insertGenerator i (arrayD f v)=f i • v := by
  funext S
  by_cases hi : i∈S
  · let T := S.erase i
    have it : i∉T := by simp [T]
    have E : insert i T=S := Finset.insert_erase hi
    change (∑ j,arrayTerm f (insertGenerator i v) S j)+insertGenerator i (arrayD f v) S=f i*v S
    rw [insertGenerator,if_pos hi]
    change _+exteriorSign T i*(∑ j,arrayTerm f v T j)=_
    rw [Finset.mul_sum,←Finset.sum_add_distrib,Finset.sum_eq_single i]
    · simp only [arrayTerm,if_pos hi,if_neg it,E,zero_add]
      change exteriorSign T i*(exteriorSign T i*f i*v S)=_
      rw [←mul_assoc,←mul_assoc,exteriorSign_square,one_mul]
    · intro j _ ji
      by_cases jt : j∈T
      · have js := Finset.mem_of_mem_erase jt
        simp [arrayTerm,js,jt]
      · have js : j∉S := by rw [←E]; simp [ji,jt]
        have ei : i∈insert j S := Finset.mem_insert_of_mem hi
        have er : (insert j S).erase i=insert j T := Finset.erase_insert_of_ne ji
        simp only [arrayTerm,if_neg js,if_neg jt,insertGenerator,if_pos ei,er]
        change exteriorSign S j*f j*(exteriorSign (insert j T) i*v (insert j T))+
          exteriorSign T i*(exteriorSign T j*f j*v (insert j T))=0
        calc
          _=(exteriorSign (R:=R) S j*exteriorSign (insert j T) i+exteriorSign T i*exteriorSign T j)*
              (f j*v (insert j T)) := by ring
          _=0 := by rw [←E,exteriorSign_cross T it jt ji.symm,zero_mul]
    · simp
  · change (∑ j,arrayTerm f (insertGenerator i v) S j)+insertGenerator i (arrayD f v) S=f i*v S
    rw [insertGenerator,if_neg hi,add_zero,Finset.sum_eq_single i]
    · simp only [arrayTerm,if_neg hi,insertGenerator,Finset.mem_insert_self,if_true,Finset.erase_insert hi]
      change exteriorSign S i*f i*(exteriorSign S i*v S)=_
      calc
        _=(exteriorSign (R:=R) S i*exteriorSign S i)*(f i*v S) := by ring
        _=_ := by rw [exteriorSign_square,one_mul]
    · intro j _ ji
      by_cases js : j∈S <;> simp [arrayTerm,js,insertGenerator,hi,ji.symm]
    · simp

def insertLinear (i : Fin k) : ExteriorArray k R →ₗ[R] ExteriorArray k R where
  toFun := insertGenerator i
  map_add' a b := by funext S; by_cases hi : i∈S <;> simp [insertGenerator,hi,mul_add]
  map_smul' r a := by funext S; by_cases hi : i∈S <;> simp [insertGenerator,hi]; ring

def scalarHomotopy (p : Fin k → R) : ExteriorArray k R →ₗ[R] ExteriorArray k R :=
  ∑ i,p i • insertLinear i

theorem scalarHomotopy_identity (f p : Fin k → R) (v : ExteriorArray k R) :
    arrayLinear f (scalarHomotopy p v)+scalarHomotopy p (arrayLinear f v)=(∑ i,p i*f i) • v := by
  simp only [scalarHomotopy,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,←Finset.sum_add_distrib,
    Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [←smul_add,←smul_smul]
  rw [arrayLinear_apply,arrayLinear_apply]
  exact congrArg (p i • ·) (insertGenerator_homotopy f i v)

end Baxter.XYZ.LocalKoszul
