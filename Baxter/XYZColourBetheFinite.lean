/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheRTT
import Baxter.XYZColourBetheRows

/-! The open operators used for Bethe creation act on the same finite
row matrix as the periodic lattice transfer. -/
noncomputable section
open Matrix
namespace Baxter.XYZ.Honeycomb.Bethe
variable {A : Type*} [CommRing A]

def siteProduct (s t : A) {n : ℕ} (v w : Fin n → Fin 3) : Matrix (Fin 3) (Fin 3) A :=
  (List.ofFn (fun i => Matrix.of (fun a b => vertex s t a (v i) b (w i)))).prod

theorem sweep_finite (s t : A) {n : ℕ} (v : Fin n → Fin 3) (a : Fin 3)
    (F : Fin 3 → List (Fin 3) → A) :
    sweep s t a (List.ofFn v) F=∑ w : Fin n → Fin 3,∑ b,siteProduct s t v w a b*F b (List.ofFn w) := by
  classical
  induction n generalizing a F with
  | zero => simp [sweep,siteProduct,Matrix.one_apply]
  | succ n ih =>
    let vs := fun i : Fin n => v i.succ
    have rhs (j : Fin 3) (w : Fin n → Fin 3) (b : Fin 3) :
        siteProduct s t v (Fin.cons j w) a b=∑ d,vertex s t a (v 0) d j*siteProduct s t vs w d b := by
      rw [siteProduct,List.ofFn_succ,List.prod_cons,Matrix.mul_apply]
      rfl
    rw [List.ofFn_succ,sweep,applyVertex_sum]
    simp_rw [ih]
    rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin 3))]
    simp only [Fintype.sum_prod_type,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    change _=siteProduct s t v (Fin.cons j w) a b*F b (List.ofFn (Fin.cons j w))
    rw [rhs,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    rw [List.ofFn_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,mul_assoc]
    rfl

theorem entry_finite (s t : A) {n : ℕ} (v : Fin n → Fin 3) (a b : Fin 3) (f : Wave A) :
    entry s t a b f (List.ofFn v)=∑ w : Fin n → Fin 3,siteProduct s t v w a b*f (List.ofFn w) := by
  change sweep _ _ _ _ _=_
  rw [sweep_finite]
  simp [mul_ite]

def transferOp (s t : A) : Module.End A (Wave A) := ∑ a : Fin 3,entry s t a a

theorem transfer_finite (s t : A) {n : ℕ} (v : Fin n → Fin 3) (f : Wave A) :
    transferOp s t f (List.ofFn v)=∑ w : Fin n → Fin 3,(siteProduct s t v w).trace*f (List.ofFn w) := by
  simp only [transferOp,LinearMap.sum_apply,Finset.sum_apply,entry_finite,Matrix.trace,Matrix.diag_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

end Baxter.XYZ.Honeycomb.Bethe
