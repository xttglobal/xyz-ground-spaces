/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCylinderExpectation
import Baxter.XYZRotatedGround

noncomputable section
open Matrix
open scoped ComplexOrder
namespace Baxter.XYZ

private def frame (U : QubitOp) (I : Type*) [Fintype I] := siteTensor (fun _ : I => U)

private theorem rotate_expectation {I : Type*} [Fintype I] [DecidableEq I]
    (U : QubitOp) (D : Matrix (Word I) (Word I) ℂ) (A : I → QubitOp) :
    localExpectation (frame U I*D*(frame U I)ᴴ) (siteTensor A) =
      localExpectation D (siteTensor fun i => Uᴴ*A i*U) := by
  let R := frame U I
  have eq : Rᴴ*siteTensor A*R=siteTensor (fun i => Uᴴ*A i*U) := by
    simp only [R,frame,tensor_conjTranspose,tensor_mul]
  change ((R*D*Rᴴ)*siteTensor A).trace=_
  rw [Matrix.mul_assoc (R*D),Matrix.mul_assoc R,Matrix.trace_mul_comm,←eq,expectation_apply]
  simp only [Matrix.mul_assoc]

private theorem inflate_rotation {I J : Type*} (e : I ↪ J) (U : QubitOp) (hu : Uᴴ*U=1)
    (A : I → QubitOp) (j : J) :
    Uᴴ*inflate e A j*U=inflate e (fun i => Uᴴ*A i*U) j := by
  classical
  by_cases hj : ∃ i,e i=j <;> simp [inflate,hj,hu]

/-- Consistency under partial trace is preserved by the same unitary change
of spin axes on every constituent, on all finite ordered cylinders. -/
theorem partial_rotation {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ↪ J) (U : QubitOp) (hu : Uᴴ*U=1) (D : Matrix (Word J) (Word J) ℂ) :
    partialDensity e (frame U J*D*(frame U J)ᴴ)=frame U I*partialDensity e D*(frame U I)ᴴ := by
  have h (A : I → QubitOp) : localExpectation (partialDensity e (frame U J*D*(frame U J)ᴴ)) (siteTensor A) =
      localExpectation (frame U I*partialDensity e D*(frame U I)ᴴ) (siteTensor A) := by
    rw [partialDensity_dual,lift_siteTensor,rotate_expectation,rotate_expectation,
      partialDensity_dual,lift_siteTensor]
    exact congrArg (localExpectation D) (congrArg siteTensor (funext (inflate_rotation e U hu A)))
  ext s t
  let A (i : I) := Matrix.single (t i) (s i) (1:ℂ)
  have hm : siteTensor A=Matrix.single t s 1 := by
    classical
    ext a b
    simp [A,siteTensor,Matrix.single_apply,Fintype.prod_boole,funext_iff,forall_and]
  have eq := h A
  rw [hm,expectation_apply,expectation_apply] at eq
  simpa only [Matrix.trace_mul_single,MulOpposite.op_one,one_smul] using eq

/-- Conjugate a consistent infinite spin state by the uniform on-site unitary. -/
def rotatedPlaneState {A : Type} (U : QubitOp) (hu : Uᴴ*U=1) (ω : InfiniteSpinState A) :
    InfiniteSpinState A where
  density f := frame U _*ω.density f*(frame U _)ᴴ
  positive f := (ω.positive f).mul_mul_conjTranspose_same _
  normalized f := by
    have h {I : Type} [Fintype I] [DecidableEq I] : (frame U I)ᴴ*frame U I=1 := by
      simp only [frame,tensor_conjTranspose,tensor_mul,hu,siteTensor_one]
    rw [Matrix.trace_mul_cycle, h,one_mul,ω.normalized]
  consistent f e := by rw [ω.consistent,partial_rotation e U hu]

theorem rotatedPlaneState_density {A I : Type} [Fintype I] [DecidableEq I] (U : QubitOp)
    (hu : Uᴴ*U=1) (ω : InfiniteSpinState A) (f : I ↪ A) :
    (rotatedPlaneState U hu ω).density f=siteTensor (fun _ : I => U)*ω.density f*
      (siteTensor (fun _ : I => U))ᴴ := rfl

theorem rotatedPlaneState_onsite {k : ℕ} (U : QubitOp) (hu : Uᴴ*U=1)
    (ω : InfiniteSpinState (Plane × Fin k))
    (h : ∀ (R : Finset Plane) t,OnsiteSymmetric (fun s => ω.density (patchSites R k) s t)) :
    ∀ (R : Finset Plane) t,OnsiteSymmetric (fun s => (rotatedPlaneState U hu ω).density (patchSites R k) s t) := by
  classical
  intro R t
  let B := frame U (R × Fin k)
  let D := ω.density (patchSites R k)
  have inner : (fun s => (D*Bᴴ) s t)∈symmetricSpace R k := by
    have e : (fun s => (D*Bᴴ) s t) = ∑ j,Bᴴ j t • (fun s => D s j) := by
      funext s; simp [Matrix.mul_apply,Finset.sum_apply,mul_comm]
    rw [e]
    exact Submodule.sum_mem _ fun j _ => (symmetricSpace R k).smul_mem _ (h R j)
  change OnsiteSymmetric (fun s => (B*D*Bᴴ) s t)
  rw [Matrix.mul_assoc]
  exact tensor_rotates_onsite U inner

end Baxter.XYZ
