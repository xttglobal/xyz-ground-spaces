/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheFinite
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-! The monodromy trace evaluated on words of fixed length equals the
physical periodic path matrix on the original boundary cuts. -/
noncomputable section
open Matrix
namespace Baxter.XYZ.Honeycomb.Bethe
variable {A : Type*} [CommRing A]

private theorem list_paths {S : Type*} [Fintype S] [DecidableEq S] (n : ℕ)
    (L : Fin (n+1) → Matrix S S A) (a b : S) :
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

theorem periodic_trace (x : ℕ) [NeZero x] (s t : A) (v w : BoundaryRow x) :
    periodic x (vertex s t) v w=(siteProduct s t (v ∘ ZMod.finEquiv x) (w ∘ ZMod.finEquiv x)).trace := by
  classical
  cases x with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    change (∑ b : Fin (n+1) → Fin 3,∏ i : Fin (n+1),vertex s t (b i) (v i) (b (i+1)) (w i))=_
    rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin 3))]
    simp only [Fintype.sum_prod_type,siteProduct,Matrix.trace,Matrix.diag_apply,list_paths]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.prod_congr rfl
    intro i _
    exact congrArg (fun d => vertex s t (Fin.cons (α:=fun _ : Fin (n+1) => Fin 3) a q i) (v i) d (w i)) (cyclic_end n a q i)

def readWave {x : ℕ} [NeZero x] (f : Wave A) (v : BoundaryRow x) : A :=
  f (List.ofFn (v ∘ ZMod.finEquiv x))

theorem readWave_transfer (x : ℕ) [NeZero x] (s t : A) (f : Wave A) :
    (periodic x (vertex s t))*ᵥreadWave f=readWave (transferOp s t f) := by
  funext v
  change (∑ w : BoundaryRow x,periodic x (vertex s t) v w*readWave f w)=_
  rw [show readWave (transferOp s t f) v=∑ w : Fin x → Fin 3,
    (siteProduct s t (v ∘ ZMod.finEquiv x) w).trace*f (List.ofFn w) from transfer_finite ..]
  let E : (Fin x → Fin 3) ≃ BoundaryRow x := (ZMod.finEquiv x).toEquiv.arrowCongr (Equiv.refl _)
  rw [←Equiv.sum_comp E]
  apply Finset.sum_congr rfl
  intro w _
  rw [periodic_trace]
  have h : E w ∘ ZMod.finEquiv x=w := by funext i; simp [E]
  rw [h]
  congr 1
  exact congrArg f (congrArg List.ofFn h)

end Baxter.XYZ.Honeycomb.Bethe
