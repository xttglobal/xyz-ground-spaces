/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeRawSquare
import Baxter.XYZKagomeArraySquare

/-! Differentials and grading signs on the four Laurent arrays of the
augmented principal cover. -/
noncomputable section
namespace Baxter.XYZ.Cech
open LocalKoszul

variable {n k x y : ℕ} (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool) (z : ℂ)

def rawLinear : RawArray n k →ₗ[ℂ] RawArray n k :=
  (arrayLinear (rawRows e index z)).restrictScalars ℂ

theorem rawLinear_apply (v : RawArray n k) : rawLinear e index z v=rawD e index z v := arrayLinear_apply _ _

theorem rawLinear_square (v : RawArray n k) : rawLinear e index z (rawLinear e index z v)=0 := by
  let f := rawRows e index z
  let E := arrayEquiv f
  apply E.injective
  change E (E.symm ((arrayComplex f).D (E (E.symm ((arrayComplex f).D (E v))))))=E 0
  rw [E.apply_symm_apply,E.apply_symm_apply,(arrayComplex f).square,map_zero]

def rawSign : RawArray n k →ₗ[ℂ] RawArray n k :=
  LinearMap.pi (fun s => (-1:ℂ)^s.card • LinearMap.proj s)

theorem rawLinear_anti (v : RawArray n k) :
    rawLinear e index z (rawSign v)= -rawSign (rawLinear e index z v) := by
  rw [rawLinear_apply,rawLinear_apply]
  funext s
  change (∑ i,arrayTerm (rawRows e index z) (rawParity v) s i) =
    -((-1:ℂ)^s.card • (∑ i,arrayTerm (rawRows e index z) v s i))
  rw [Finset.smul_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i∈s
  · simp [arrayTerm,h]
  · simp [arrayTerm,rawParity,h,Finset.card_insert_of_notMem h,pow_succ,Algebra.smul_def]
    ring

def squareLinear : RawSquare n k →ₗ[ℂ] RawSquare n k where
  toFun := squareD e index z
  map_add' a b := by
    dsimp only [squareD]
    simp only [←rawLinear_apply,map_add,Prod.fst_add,Prod.snd_add,Prod.mk_add_mk]
    exact Prod.ext rfl (Prod.ext (by abel) (Prod.ext (by abel) (by abel)))
  map_smul' r a := by
    dsimp only [squareD]
    simp only [←rawLinear_apply,map_smul,Prod.smul_fst,Prod.smul_snd,Prod.smul_mk,smul_sub,smul_add,RingHom.id_apply]

def squareSign : RawSquare n k →ₗ[ℂ] RawSquare n k where
  toFun := squareParity
  map_add' a b := by
    change (rawSign (a.1+b.1),-rawSign (a.2.1+b.2.1),-rawSign (a.2.2.1+b.2.2.1),rawSign (a.2.2.2+b.2.2.2))=_
    simp only [map_add,neg_add_rev,add_comm]
    rfl
  map_smul' r a := by
    change (rawSign (r • a.1),-rawSign (r • a.2.1),-rawSign (r • a.2.2.1),rawSign (r • a.2.2.2))=_
    change (rawSign (r • a.1),-rawSign (r • a.2.1),-rawSign (r • a.2.2.1),rawSign (r • a.2.2.2))=
      (r • rawSign a.1,r • (-rawSign a.2.1),r • (-rawSign a.2.2.1),r • rawSign a.2.2.2)
    simp only [map_smul,smul_neg]

theorem squareLinear_square (a : RawSquare n k) : squareLinear e index z (squareLinear e index z a)=0 := by
  change squareD e index z (squareD e index z a)=0
  simp only [squareD,←rawLinear_apply,map_sub,map_add,rawLinear_square,sub_zero]
  change (_,_,_,_)=(0,0,0,0)
  exact Prod.ext rfl (Prod.ext (by abel) (Prod.ext (by abel) (by abel)))

theorem squareLinear_anti (a : RawSquare n k) : squareLinear e index z (squareSign a) =
    -squareSign (squareLinear e index z a) := by
  change squareD e index z (squareParity a) = -squareParity (squareD e index z a)
  simp only [squareD,squareParity,←rawLinear_apply,show rawParity (n:=n) (k:=k)=rawSign.toFun from rfl]
  simp only [LinearMap.toFun_eq_coe,map_sub,map_add,map_neg,rawLinear_anti,neg_neg,Prod.neg_mk]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · abel
    · apply Prod.ext <;> abel

end Baxter.XYZ.Cech
