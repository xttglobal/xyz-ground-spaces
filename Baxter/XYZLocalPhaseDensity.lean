/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCylinderExpectation
import Baxter.XYZPureQubit
import Baxter.XYZUnorderedFace

noncomputable section
open Matrix
namespace Baxter.XYZ

def wordTriple : Word (Fin 3) ≃ Triple where
  toFun v := (v 0,v 1,v 2)
  invFun t := ![t.1,t.2.1,t.2.2]
  left_inv v := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

def faceWordExcess (z : ℝ) := (h z-e z • 1).submatrix wordTriple wordTriple

theorem tensor_projection {I : Type*} [Fintype I] [DecidableEq I] (v : I → Spinor) :
    siteTensor (fun i => vecMulVec (v i) (star (v i))) =
      vecMulVec (productVector v) (star (productVector v)) := by
  ext s t
  simp [siteTensor,vecMulVec,productVector,star_prod,Finset.prod_mul_distrib]

theorem lift_face_excess {I : Type*} [Fintype I] [DecidableEq I] (f : Face I) (z : ℝ) :
    liftCylinder f (faceWordExcess z)=liftFace f (h z-e z • 1) := by
  classical
  apply Matrix.ext
  intro s t
  simp only [liftCylinder,liftFace,faceWordExcess,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,
    wordSplit_apply,split_apply,Matrix.one_apply]
  by_cases hs : (fun j : Outside f => s j.val)=(fun j : Outside f => t j.val) <;> simp [hs,wordTriple]

end Baxter.XYZ
