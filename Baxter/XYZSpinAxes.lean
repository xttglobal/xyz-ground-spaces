/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZFace
import Mathlib.GroupTheory.Perm.Sign

noncomputable section
open Matrix
namespace Baxter.XYZ

def spinAxis (j : Fin 3) : Matrix Bool Bool ℂ := ![(sx : Matrix Bool Bool ℂ),sy,sz] j

private theorem spinAxis_hermitian (j : Fin 3) : (spinAxis j).IsHermitian := by
  ext a b
  fin_cases j <;> cases a <;> cases b <;>
    norm_num [spinAxis,sx,sy,sz,Matrix.conjTranspose_apply,Matrix.cons_val]

private theorem spinAxis_square (j : Fin 3) : spinAxis j*spinAxis j=(1/4:ℂ) • 1 := by
  ext a b
  fin_cases j <;> cases a <;> cases b <;>
    norm_num [spinAxis,sx,sy,sz,Matrix.mul_apply,Fintype.sum_bool,Matrix.cons_val,Matrix.one_apply,Complex.I_sq] <;>
    ring_nf <;> norm_num [Complex.I_sq]

private theorem spinAxis_anticommute (i j : Fin 3) (h : i≠j) : spinAxis i*spinAxis j= -(spinAxis j*spinAxis i) := by
  ext a b
  fin_cases i <;> fin_cases j <;> cases a <;> cases b <;>
    norm_num [spinAxis,sx,sy,sz,Matrix.mul_apply,Fintype.sum_bool,Matrix.cons_val] at * <;> ring

structure SpinAxisChange (π : Equiv.Perm (Fin 3)) where
  matrix : Matrix Bool Bool ℂ
  left_unitary : matrixᴴ*matrix=1
  right_unitary : matrix*matrixᴴ=1
  sign : Fin 3 → ℂ
  sign_square : ∀ i,sign i*sign i=1
  transport : ∀ i,matrix*spinAxis i=sign i • (spinAxis (π i)*matrix)

private def spinAxisSwap (i j : Fin 3) (h : i≠j) : SpinAxisChange (Equiv.swap i j) := by
  let A := spinAxis i+spinAxis j
  let s : ℂ := Real.sqrt 2
  have hs : s*s=2 := by dsimp [s]; exact_mod_cast Real.mul_self_sqrt (by norm_num : (0:ℝ)≤2)
  have herm : Aᴴ=A := (spinAxis_hermitian i).add (spinAxis_hermitian j)
  have ss : star s=s := by simp [s]
  have hA : A*A=(1/2:ℂ) • 1 := by
    simp only [A,add_mul,mul_add,spinAxis_square]
    rw [spinAxis_anticommute i j h]
    module
  have hu : (s • A)*(s • A)=1 := by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hs,hA,smul_smul]
    norm_num
  let eps (k : Fin 3) : ℂ := if k=i ∨ k=j then 1 else -1
  refine ⟨s • A,?_,?_,eps,?_,?_⟩
  · simpa only [Matrix.conjTranspose_smul,ss,herm] using hu
  · simpa only [Matrix.conjTranspose_smul,ss,herm] using hu
  · intro k; by_cases hk : k=i ∨ k=j <;> simp [eps,hk]
  · intro k
    have E : A*spinAxis k=eps k • (spinAxis (Equiv.swap i j k)*A) := by
      by_cases hi : k=i
      · subst k
        simp [A,eps,add_mul,mul_add,spinAxis_square,add_comm]
      by_cases hj : k=j
      · subst k
        simp [A,eps,add_mul,mul_add,spinAxis_square,add_comm]
      simp only [A,eps,hi,hj,or_self,if_false,Equiv.swap_apply_of_ne_of_ne hi hj,add_mul,mul_add,
        spinAxis_anticommute i k (Ne.symm hi),spinAxis_anticommute j k (Ne.symm hj),neg_one_smul,neg_add]
    rw [Matrix.smul_mul,E,Matrix.mul_smul,smul_comm]

private def SpinAxisChange.comp {π σ : Equiv.Perm (Fin 3)} (A : SpinAxisChange π) (B : SpinAxisChange σ) :
    SpinAxisChange (π*σ) where
  matrix := A.matrix*B.matrix
  left_unitary := by
    rw [conjTranspose_mul,← Matrix.mul_assoc (B.matrixᴴ*A.matrixᴴ),Matrix.mul_assoc B.matrixᴴ,
      A.left_unitary,mul_one,B.left_unitary]
  right_unitary := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc A.matrix B.matrix,B.right_unitary,
      mul_one,A.right_unitary]
  sign i := B.sign i*A.sign (σ i)
  sign_square i := by
    calc _ = (B.sign i*B.sign i)*(A.sign (σ i)*A.sign (σ i)) := by ring
         _ = 1 := by rw [A.sign_square,B.sign_square,mul_one]
  transport i := by
    rw [Matrix.mul_assoc,B.transport,Matrix.mul_smul,← Matrix.mul_assoc,A.transport,Matrix.smul_mul,
      Matrix.mul_assoc,smul_smul]
    rfl

/-- Every permutation of XYZ exchange axes is implemented by a physical qubit
unitary. The spin signs disappear from a bond because each axis occurs twice. -/
theorem spinAxisChange_nonempty (π : Equiv.Perm (Fin 3)) : Nonempty (SpinAxisChange π) := by
  induction π using Equiv.Perm.swap_induction_on with
  | one => exact ⟨⟨1,by simp,by simp,fun _ => 1,fun _ => by simp,fun _ => by simp⟩⟩
  | swap_mul π i j h ih =>
    obtain ⟨U⟩ := ih
    exact ⟨(spinAxisSwap i j h).comp U⟩

end Baxter.XYZ
