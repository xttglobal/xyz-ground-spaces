/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZSingleTriangle
import Baxter.XYZTrialEnergy

noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Baxter.XYZ

private theorem rows_orthogonal (z : ℝ) :
    rows z * (rows z)ᴴ = ((3+(z:ℂ)^2)) • 1 := by
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,rows,Fintype.sum_prod_type,Bool.xor] <;> ring

theorem faceBound_eq (z : ℝ) : faceBound z=(3+z^2)/2 := by
  have H := Matrix.l2_opNorm_conjTranspose_mul_self ((rows z)ᴴ)
  rw [conjTranspose_conjTranspose,rows_orthogonal,Matrix.l2_opNorm_conjTranspose] at H
  have hn : ‖(3:ℂ)+(z:ℂ)^2‖ = 3+z^2 := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_ofNat 3,← Complex.ofReal_add,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [norm_smul,hn,norm_one,mul_one] at H
  rw [faceBound,physical_gram,norm_smul,Matrix.l2_opNorm_conjTranspose_mul_self,← H]
  norm_num
  ring

private theorem total_face_sum (z : ℝ) :
    (∑ j, ((h z-e z • 1) *ᵥ (fun _ : Triple => (1:ℂ))) j) = (3+(z:ℂ))^2 := by
  rw [physical_gram]
  simp [Matrix.mulVec,dotProduct,Matrix.mul_apply,rows,Matrix.conjTranspose_apply,
    Fintype.sum_prod_type,Bool.xor]
  ring

private theorem lifted_polarization {I : Type*} [Fintype I] [DecidableEq I] (f : Face I)
    (z : ℝ) :
    let u := fun _ : Word I => (1:ℂ)
    star u ⬝ᵥ (liftFace f (h z-e z • 1) *ᵥ u) = ((3+(z:ℂ))^2/8)*(star u ⬝ᵥ u) := by
  classical
  dsimp only
  simp only [dotProduct,Pi.star_apply,star_one,one_mul,lift_mulVec]
  let A := h z-e z • 1
  have ht := (split f).sum_comp (fun p => (A *ᵥ (fun _ => (1:ℂ))) p.1)
  rw [ht,Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
  have hc := Fintype.card_congr (split f)
  have h3 : Fintype.card Triple=8 := by decide
  rw [Fintype.card_prod,h3] at hc
  rw [show ∑ j,(A *ᵥ (fun _ => (1:ℂ))) j=(3+(z:ℂ))^2 from total_face_sum z,hc]
  push_cast
  ring

private theorem single_shift_faces {k : ℕ} (hk : 0<k) (z : ℝ) :
    singleTriangleH k z-((k:ℂ)^2*e z) • 1 =
      (k:ℂ)⁻¹ • ∑ p,liftFace (singleFaces k p) (h z-e z • 1) := by
  have h : (k:ℂ)≠0 := by exact_mod_cast hk.ne'
  have eq : (k:ℂ)^2*e z=(k:ℂ)⁻¹*((Fintype.card (Fin 3 → Fin k):ℂ)*e z) := by
    simp [Fintype.card_pi]
    field_simp
  rw [singleTriangleH,eq,← smul_smul,← smul_sub,volume_shift]

theorem single_triangle_polarized {k : ℕ} (hk : 0<k) (z : ℝ) :
    let u := fun _ : Word (Fin 3 × Fin k) => (1:ℂ)
    star u ⬝ᵥ ((singleTriangleH k z-((k:ℂ)^2*e z) • 1) *ᵥ u) =
      ((k:ℂ)^2*(3+(z:ℂ))^2/8)*(star u ⬝ᵥ u) := by
  dsimp only
  rw [single_shift_faces hk,smul_mulVec,Matrix.sum_mulVec,dotProduct_smul,dotProduct_sum]
  simp only [lifted_polarization,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,smul_eq_mul,
    Fintype.card_pi,Fintype.card_fin,Finset.prod_const,Nat.cast_pow]
  have h : (k:ℂ)≠0 := by exact_mod_cast hk.ne'
  field_simp

private theorem single_half_witness (z : ℝ) :
    ∃ v : Word (Fin 3 × Fin 1) → ℂ, OnsiteSymmetric v ∧ v≠0 ∧
      (singleTriangleH 1 z-((1:ℂ)^2*e z) • 1) *ᵥ v = ((3+(z:ℂ)^2)/2) • v := by
  let f := singleFaces 1 (fun _ => 0)
  let u := rows z false
  let v := fun s => u (split f s).1
  refine ⟨v,?_,?_,?_⟩
  · intro π s
    exact congrArg v (funext fun i => congrArg s (Prod.ext rfl (Subsingleton.elim _ _)))
  · intro he
    have H := congrFun he ((split f).symm ((false,true,true),fun _ => false))
    simp [v,u,rows,Bool.xor] at H
  · have evec : (h z-e z • 1) *ᵥ u = ((3+(z:ℂ)^2)/2) • u := by
      rw [physical_gram]
      funext ⟨a,b,c⟩
      cases a <;> cases b <;> cases c <;>
        simp [Matrix.mulVec,dotProduct,Matrix.mul_apply,u,rows,Matrix.conjTranspose_apply,
          Fintype.sum_prod_type,Bool.xor] <;> ring
    rw [show singleTriangleH 1 z-((1:ℂ)^2*e z) • 1 = _ from
      (by simpa only [Nat.cast_one] using single_shift_faces (by decide : 0<1) z)]
    simp only [inv_one,one_smul,Fintype.sum_unique]
    funext s
    change (liftFace f _ *ᵥ v) s=_
    rw [lift_mulVec]
    simpa [v] using congrFun evec (split f s).1

/-- An on-site symmetric three-spin state whose defect expectation dominates
the coefficient obtained from the constituent spin-half faces. -/
theorem single_triangle_norm_witness {k : ℕ} (hk : 0<k) (z : ℝ) (hz : 0≤z) (h1 : z≤1) :
    ∃ v : Word (Fin 3 × Fin k) → ℂ, OnsiteSymmetric v ∧ v≠0 ∧
      (k*faceBound z)*(star v ⬝ᵥ v).re ≤
        (star v ⬝ᵥ ((singleTriangleH k z-((k:ℂ)^2*e z) • 1) *ᵥ v)).re := by
  rw [faceBound_eq]
  by_cases he : k=1
  · subst k
    obtain ⟨v,hs,hv,he⟩ := single_half_witness z
    refine ⟨v,hs,hv,?_⟩
    simp only [Nat.cast_one,he,dotProduct_smul,smul_eq_mul,one_mul]
    have hr : (3+(z:ℂ)^2)/2 = (((3+z^2)/2:ℝ):ℂ) := by push_cast; rfl
    rw [hr,Complex.re_ofReal_mul]
  · let u := fun _ : Word (Fin 3 × Fin k) => (1:ℂ)
    refine ⟨u,fun _ _ => rfl,fun he => one_ne_zero (congrFun he (fun _ => false)),?_⟩
    rw [single_triangle_polarized hk]
    have hr : ((k:ℂ)^2*(3+(z:ℂ))^2/8) = (((k:ℝ)^2*(3+z)^2/8:ℝ):ℂ) := by push_cast; rfl
    rw [hr,Complex.re_ofReal_mul]
    apply mul_le_mul_of_nonneg_right _ (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg u)).1
    have hk2 : (2:ℝ)≤k := by exact_mod_cast (show 2≤k by omega)
    have hh : (3+z^2)/2 ≤ 2*((3+z)^2/8) := by nlinarith [mul_nonneg hz (sub_nonneg.mpr h1)]
    calc
      _ ≤ (k:ℝ)*(2*((3+z)^2/8)) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ (k:ℝ)*((k:ℝ)*((3+z)^2/8)) := by gcongr
      _ = _ := by ring

end Baxter.XYZ
