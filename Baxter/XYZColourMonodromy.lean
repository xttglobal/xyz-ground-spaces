/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZSignedColourTransfer
import Mathlib.Data.List.OfFn

noncomputable section
open Matrix
namespace Baxter.XYZ.Honeycomb

/-- Auxiliary matrix for one vertical pair in the signed rational transfer. -/
def colourVertex (v w : Fin 3) : Matrix (Fin 3) (Fin 3) ℤ :=
  (if v=w then 1 else 0)-Matrix.single w v 1

theorem colourVertex_apply (v w b d : Fin 3) :
    colourVertex v w b d=antisymmetricVertex b v d w := by
  unfold colourVertex antisymmetricVertex
  by_cases hv : v=w <;> by_cases hd : d=b <;> simp [hv,hd,Ne.symm,
    Matrix.sub_apply,Matrix.single_apply,eq_comm,and_comm]

/-- Product in the three-dimensional horizontal auxiliary space, before its
two cut indices are contracted. -/
def colourMonodromy (x : ℕ) [NeZero x] (v w : BoundaryRow x) :=
  (List.ofFn (fun i : Fin x => colourVertex (v (ZMod.finEquiv x i)) (w (ZMod.finEquiv x i)))).prod

private theorem list_paths {S : Type*} [Fintype S] [DecidableEq S] (n : ℕ)
    (L : Fin (n+1) → Matrix S S ℤ) (a b : S) :
    (List.ofFn L).prod a b = ∑ t : Fin n → S,∏ i : Fin (n+1),
      L i (Fin.cons (α:=fun _ => S) a t i) (Fin.snoc (α:=fun _ => S) t b i) := by
  classical
  induction n generalizing a with
  | zero => simp [List.ofFn_succ,Fin.snoc_zero]
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons,Matrix.mul_apply,←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => S))]
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro c _
    rw [ih,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    conv_rhs =>
      change ∏ i : Fin (n+2),L i (Fin.cons (α:=fun _ => S) a (Fin.cons c v) i)
        (Fin.snoc (α:=fun _ => S) (Fin.cons c v) b i)
      rw [←Fin.cons_snoc_eq_snoc_cons,Fin.prod_univ_succ]
    simp

private theorem cyclic_end {S : Type*} (n : ℕ) (a : S) (v : Fin n → S) (i : Fin (n+1)) :
    Fin.cons (α:=fun _ => S) a v (i+1)=Fin.snoc (α:=fun _ => S) v a i := by
  induction i using Fin.lastCases with
  | last => simp
  | cast j =>
    have h : j.castSucc+1=j.succ := Fin.coeSucc_eq_succ
    simp [h]

/-- The physical periodic sign transfer is the diagonal auxiliary trace of
the product of the local rational matrices, with the exact occupation twist. -/
theorem transfer_monodromy (x : ℕ) [NeZero x] (v w : BoundaryRow x) :
    antisymmetricTransfer x v w=∑ a : Fin 3,signValue (boundaryTwist v a)*colourMonodromy x v w a a := by
  classical
  cases x with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    change (∑ b : Fin (n+1) → Fin 3,signValue (boundaryTwist v (b 0))*
      ∏ i : Fin (n+1),antisymmetricVertex (b i) (v i) (b (i+1)) (w i)) = _
    rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin 3))]
    simp only [Fintype.sum_prod_type,colourMonodromy,list_paths,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro t _
    simp only [Fin.consEquiv_apply,Fin.cons_zero,cyclic_end,colourVertex_apply]
    rfl

end Baxter.XYZ.Honeycomb
