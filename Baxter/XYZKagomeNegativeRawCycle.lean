/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeAmbientDiagonal
import Baxter.XYZKagomeRawSquareOperators
import Baxter.XYZKagomeTorusContraction

/-! Read every exterior layer of a homogeneous physical total cycle
as a regular cubical array on the common Laurent torus. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {n k x y : ℕ} (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool) (z : ℂ)

def cycleArray {q : ℤ} (v : (physicalColumns e index z).totalCycles q) (c : SpinCell) : RawArray n k :=
  fun S => (AddMonoidAlgebra.coeffLinearEquiv ℂ).symm (sample (spinTwist e index S) c (v.val S.card S))

theorem cycleArray_regular {q : ℤ} (v : (physicalColumns e index z).totalCycles q) (c : Fin n → Option Bool) :
    rawAllowed e index c (cycleArray e index z v (List.ofFn c)) :=
  fun _ => sample_cellLaurent _ _ _ List.length_ofFn

theorem cycleArray_closed {q : ℤ} (v : (physicalColumns e index z).totalCycles q) (c : SpinCell) (hc : c.length=n) :
    cubicalTotal (rawLinear e index z) rawSign (cycleArray e index z v) c=0 := by
  funext S
  let A := cycleArray e index z v
  have h := congrFun (congrFun v.property.2 S.card) S
  let d := spinTwist e index S
  change (-1:ℂ)^S.card • (laurentColumn d).D (v.val S.card S)+(physicalSubsetRows e index z).boundary (v.val (S.card+1)) S=0 at h
  have H := congrArg (sample d c) h
  rw [map_add,map_smul,map_zero,sample_cell_d d _ _ hc] at H
  rw [sample_raw_horizontal e index z (v.val (S.card+1)) (A c) S c (fun i hi => by
    change sample _ c (v.val (S.card+1) (insert i S))=sample _ c (v.val (insert i S).card (insert i S))
    rw [Finset.card_insert_of_notMem hi])] at H
  let pr : RawArray n k →+ Laurent (Fin n) := (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap.toAddMonoidHom.comp
    ((LinearMap.proj (R:=ℂ) (φ:=fun _ : Finset (Fin k) => TorusAlgebra n) S).toAddMonoidHom)
  have cb := cellBoundary_hom pr A c
  change cellBoundary (fun t => sample d t (v.val S.card S)) c=((cellBoundary A c) S).coeff at cb
  rw [cb,add_comm] at H
  apply (AddMonoidAlgebra.coeffLinearEquiv ℂ).injective
  change (rawLinear e index z (A c) S+(-1:ℂ)^S.card • (cellBoundary A c S)).coeff=(0:TorusAlgebra n).coeff
  rw [rawLinear_apply]
  simpa only [AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_smul,AddMonoidAlgebra.coeff_zero] using H

theorem negativeArray_vertex (v : (physicalColumns e index z).totalCycles (-(x*y:ℕ):ℤ)) :
    cycleArray e index z v (List.replicate n (some false))=fun S =>
      (AddMonoidAlgebra.coeffLinearEquiv ℂ).symm (sample (spinTwist e index S)
        (List.replicate n (some false)) (v.val (x*y) S)) := by
  funext S
  unfold cycleArray
  by_cases hs : S.card=x*y
  · rw [hs]
  have non : cellDegree (List.replicate n (some false))≠(S.card:ℤ)+(-(x*y:ℕ):ℤ) := by
    have h : (List.replicate n (some false)).count (none:Option Bool)=0 := List.count_eq_zero_of_not_mem (by simp)
    unfold cellDegree
    rw [h]; omega
  rw [(cell_cochains_graded _ _ _).mp (v.property.1 S.card S).1 _ (by simp) non,(v.property.1 (x*y) S).2 hs]
  simp

theorem rawSign_involution (v : RawArray n k) : rawSign (rawSign v)=v := by
  funext S
  change (-1:ℂ)^S.card • ((-1:ℂ)^S.card • v S)=v S
  rw [smul_smul,←mul_pow,neg_one_mul,neg_neg,one_pow,one_smul]

end Baxter.XYZ.Cech
