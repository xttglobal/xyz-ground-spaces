/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourSectors
import Baxter.XYZTensorMultiplication

noncomputable section
open Matrix
open scoped ComplexOrder
namespace Baxter.XYZ.Honeycomb

variable {I : Type*} [Fintype I] [DecidableEq I]

private def letterAt (i : I) (M : Matrix (Fin 3) (Fin 3) ℂ) :=
  siteTensor (fun j => if j=i then M else 1)

private theorem letterAt_mul (i : I) (M N : Matrix (Fin 3) (Fin 3) ℂ) :
    letterAt i M*letterAt i N=letterAt i (M*N) := by
  unfold letterAt
  rw [tensor_mul]
  apply congrArg siteTensor
  funext j
  by_cases h : j=i <;> simp [h]

private theorem letterAt_comm {i j : I} (h : i≠j) (M N : Matrix (Fin 3) (Fin 3) ℂ) :
    letterAt i M*letterAt j N=letterAt j N*letterAt i M := by
  simp only [letterAt,tensor_mul]
  apply congrArg siteTensor
  funext k
  by_cases hk : k=i
  · subst k; simp [h]
  · simp [hk]

/-- Sum over all positions where a vertical letter a can be replaced by b. -/
def recolour (a b : Fin 3) : Matrix (I → Fin 3) (I → Fin 3) ℂ :=
  ∑ i,letterAt i (Matrix.single b a 1)

private theorem recolour_adjoint (a b : Fin 3) :
    (recolour (I:=I) a b)ᴴ=recolour b a := by
  unfold recolour
  rw [conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [letterAt,tensor_conjTranspose,letterAt]
  apply congrArg siteTensor
  funext j
  by_cases h : j=i <;> simp [h,Matrix.conjTranspose_single]

theorem recolour_commutator (a b : Fin 3) :
    (recolour (I:=I) a b)ᴴ*recolour a b-recolour a b*(recolour a b)ᴴ =
      recolour a a-recolour b b := by
  rw [recolour_adjoint]
  let L (i : I) := letterAt i (Matrix.single a b 1)
  let R (i : I) := letterAt i (Matrix.single b a 1)
  change (∑ i,L i)*(∑ j,R j)-(∑ j,R j)*(∑ i,L i) = _
  rw [Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib]
  unfold recolour
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · dsimp only [L,R]
    simp only [letterAt_mul,Matrix.single_mul_single_same,mul_one]
  · intro j _ hji
    exact sub_eq_zero.mpr (letterAt_comm hji.symm _ _)
  · simp

private theorem diagonal_letter (i : I) (a : Fin 3) (s t : I → Fin 3) :
    letterAt i (Matrix.single a a (1:ℂ)) s t=if s=t ∧ s i=a then 1 else 0 := by
  classical
  have h (j : I) :
      (if j=i then Matrix.single a a (1:ℂ) else 1) (s j) (t j)=
        if s j=t j ∧ (j=i → s j=a) then 1 else 0 := by
    by_cases hj : j=i
    · subst j; simp only [if_true,true_implies,Matrix.single_apply]; split_ifs <;> grind
    · simp [hj,Matrix.one_apply]
  simp only [letterAt,siteTensor,Matrix.of_apply,h,Fintype.prod_boole,forall_and]
  simp [funext_iff]

theorem recolour_diagonal (a : Fin 3) :
    recolour (I:=I) a a=Matrix.diagonal (fun s => ∑ i : I,if s i=a then (1:ℂ) else 0) := by
  ext s t
  simp only [recolour,Matrix.sum_apply,diagonal_letter,Matrix.diagonal_apply]
  by_cases h : s=t <;> simp [h]

/-- Occupation number of one colour in a finite row. -/
def wordCount (w : I → Fin 3) (a : Fin 3) : ℕ :=
  ∑ i,if w i=a then 1 else 0

private theorem single_letter (i : I) (a b : Fin 3) (s t : I → Fin 3) :
    letterAt i (Matrix.single b a (1:ℂ)) s t=
      if s i=b ∧ t=Function.update s i a then 1 else 0 := by
  classical
  have h (j : I) : (if j=i then Matrix.single b a (1:ℂ) else 1) (s j) (t j)=
      if (j=i → s i=b) ∧ t j=Function.update s i a j then 1 else 0 := by
    by_cases hj : j=i
    · subst j
      simp only [if_true,Function.update_self,true_implies,Matrix.single_apply]
      split_ifs <;> grind
    · simp [hj,Matrix.one_apply,eq_comm]
  simp only [letterAt,siteTensor,Matrix.of_apply,h,Fintype.prod_boole,forall_and]
  simp [funext_iff]

theorem recolour_apply (a b : Fin 3) (v : (I → Fin 3) → ℂ) (s : I → Fin 3) :
    (recolour a b *ᵥ v) s=∑ i,if s i=b then v (Function.update s i a) else 0 := by
  classical
  simp only [recolour,Matrix.sum_mulVec,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.mulVec,dotProduct,single_letter,ite_and,ite_mul,one_mul,zero_mul]
  by_cases h : s i=b <;> simp [h]

theorem recolour_mul_apply (a b : Fin 3) (M : Matrix (I → Fin 3) (I → Fin 3) ℂ)
    (s t : I → Fin 3) :
    (recolour (I:=I) a b*M) s t=∑ i,if s i=b then M (Function.update s i a) t else 0 :=
  recolour_apply a b (fun w => M w t) s

theorem mul_recolour_apply (a b : Fin 3) (M : Matrix (I → Fin 3) (I → Fin 3) ℂ)
    (s t : I → Fin 3) :
    (M*recolour (I:=I) a b) s t=∑ i,if t i=a then M s (Function.update t i b) else 0 := by
  classical
  have tr : (recolour (I:=I) a b)ᵀ=recolour b a := by
    ext u v
    simp only [Matrix.transpose_apply,recolour,Matrix.sum_apply,single_letter]
    apply Finset.sum_congr rfl
    intro i _
    have h : v i=b ∧ u=Function.update v i a ↔ u i=a ∧ v=Function.update u i b := by
      constructor <;> rintro ⟨h,rfl⟩ <;> simp [h]
    simp only [h]
  have e := recolour_mul_apply b a Mᵀ t s
  rwa [←tr,←Matrix.transpose_mul,Matrix.transpose_apply] at e

/-- On a fixed sector with more a than b, lowering one a to b does
not annihilate a nonzero vector. This applies in particular to a transfer
eigenvector once the row transfer commutes with the total recolouring. -/
theorem recolour_ne_zero (a b : Fin 3)
    (v : (I → Fin 3) → ℂ) (hv : v≠0) (na nb : ℕ) (hne : nb<na)
    (weights : ∀ w,v w≠0 → wordCount w a=na ∧ wordCount w b=nb) :
    recolour a b *ᵥ v≠0 := by
  have count (d : Fin 3) (w : I → Fin 3) :
      (∑ i,if w i=d then (1:ℂ) else 0)=(wordCount w d:ℂ) := by
    unfold wordCount
    push_cast
    rfl
  have pop (d : Fin 3) (n : ℕ) (h : ∀ w,v w≠0 → wordCount w d=n) :
      recolour d d *ᵥ v=(n:ℂ) • v := by
    rw [recolour_diagonal]
    funext w
    simp only [Matrix.mulVec_diagonal,Pi.smul_apply,smul_eq_mul,count]
    by_cases hw : v w=0
    · simp [hw]
    · rw [h w hw]
  let X := recolour (I:=I) a b
  have hD : (Xᴴ*X-X*Xᴴ) *ᵥ v=(((na:ℝ)-(nb:ℝ)):ℂ) • v := by
    rw [recolour_commutator,sub_mulVec,pop a na (fun w h => (weights w h).1),
      pop b nb (fun w h => (weights w h).2),←sub_smul]
    push_cast
    rfl
  intro zero
  change X *ᵥ v=0 at zero
  rw [sub_mulVec,←mulVec_mulVec,zero,mulVec_zero,zero_sub] at hD
  have h := congrArg (fun w => star v ⬝ᵥ w) hD
  simp only [dotProduct_neg,dotProduct_smul,smul_eq_mul] at h
  have equal := congrArg Complex.re h
  rw [Complex.neg_re,←Complex.ofReal_sub,Complex.re_ofReal_mul] at equal
  have pos := (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hv)).1
  have nonneg := (Complex.nonneg_iff.mp ((posSemidef_self_mul_conjTranspose X).dotProduct_mulVec_nonneg v)).1
  linarith only [equal,nonneg,mul_pos (sub_pos.mpr (show (nb:ℝ)<na by exact_mod_cast hne)) pos]

end Baxter.XYZ.Honeycomb
