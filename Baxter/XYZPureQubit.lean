/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZQubitTomography
import Baxter.XYZVolume

noncomputable section
open Matrix
open scoped ComplexOrder
namespace Baxter.XYZ

/-- Every trace-one Hermitian qubit projection is the density matrix of a
unit spinor. Choosing a positive diagonal entry also covers the pole of
either affine slope chart. -/
theorem pure_qubit_spinor (D : QubitOp) (hP : D.PosSemidef) (h1 : D.trace=1) (h2 : D*D=D) :
    ∃ v : Spinor, star v ⬝ᵥ v=1 ∧ D=vecMulVec v (star v) := by
  have hsum : D true true+D false false=1 := by simpa [Matrix.trace,add_comm] using h1
  have hdet : D true true*D false false=D true false*D false true := by
    have hh := congrFun (congrFun h2 true) true
    simp only [Matrix.mul_apply,Fintype.sum_bool] at hh
    linear_combination D true true*hsum-hh
  have somePos : ∃ i, 0<(D i i).re := by
    by_contra! he
    have hsum' := congrArg Complex.re hsum
    simp at hsum'
    linarith [he true,he false]
  obtain ⟨j,hj⟩ := somePos
  let r : ℝ := Real.sqrt (D j j).re
  have hr : 0<r := Real.sqrt_pos.mpr hj
  have hn : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  have hd : ((D j j).re:ℂ)=D j j := by
    refine Complex.ext ?_ ?_
    · rfl
    exact (Complex.nonneg_iff.mp (hP.diag_nonneg (i:=j))).2
  have hs : (r:ℂ)^2=D j j := by
    rw [← hd]
    exact_mod_cast Real.sq_sqrt hj.le
  let v : Spinor := fun a => D a j/(r:ℂ)
  have he : D=vecMulVec v (star v) := by
    ext a b
    change D a b = D a j/(r:ℂ)*star (D b j/(r:ℂ))
    simp only [star_div₀, RCLike.star_def,Complex.conj_ofReal]
    rw [show (starRingEnd ℂ) (D b j)=D j b from hP.isHermitian.apply _ _]
    field_simp
    have cross : D a b * D j j = D a j * D j b := by
      cases a <;> cases b <;> cases j <;> first | rfl | linear_combination hdet | linear_combination -hdet | ring
    linear_combination cross + D a b*hs
  refine ⟨v,?_,he⟩
  rw [he] at h1
  simpa [dotProduct,Matrix.trace,Matrix.vecMulVec,mul_comm] using h1

/-- The compact phase coordinates used for mixing are ordered one-site
density matrices. This condition identifies precisely the ordered physical
spin rays in the homogeneous product equations. -/
def IsPhaseDensity (z : ℝ) (D : Fin 3 → QubitOp) : Prop :=
  ∃ v : Fin 3 → Spinor, (∀ j, star (v j) ⬝ᵥ v j=1 ∧ D j=vecMulVec (v j) (star (v j))) ∧
    Phase z (v 0) (v 1) (v 2)

end Baxter.XYZ
