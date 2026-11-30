/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourTiling
import Baxter.XYZColourCrystalPhase

noncomputable section
open Matrix
namespace Baxter.XYZ.Honeycomb

abbrev BasedColouring (x y : ℕ) (a : BoundaryRow x) :=
  {c : Colouring x y // bottom c=a}

private def rowPaths {A : Type*} (T : Matrix A A ℕ) {n : ℕ} (a b : A) (v : Fin n → A) :=
  ∏ i : Fin (n+1),T (Fin.cons (α:=fun _ => A) a v i) (Fin.snoc (α:=fun _ => A) v b i)

private theorem entry_paths {A : Type*} [Fintype A] [DecidableEq A] (T : Matrix A A ℕ) (n : ℕ) (a b : A) :
    (T^(n+1)) a b=∑ v : Fin n → A,rowPaths T a b v := by
  induction n generalizing a with
  | zero => simp [rowPaths,Fin.snoc_zero]
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply,←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => A))]
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [ih,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    change T a t*rowPaths T t b v=rowPaths T a b (Fin.cons t v)
    unfold rowPaths
    conv_rhs => rw [←Fin.cons_snoc_eq_snoc_cons,Fin.prod_univ_succ]
    simp

private def basedRows {A : Type*} (n : ℕ) (a : A) :
    (Fin n → A) ≃ {r : Fin (n+1) → A // r 0=a} where
  toFun v := ⟨Fin.cons a v,Fin.cons_zero _ _⟩
  invFun r := Fin.tail r.val
  left_inv v := by simp
  right_inv r := by
    apply Subtype.ext
    change Fin.cons a (Fin.tail r.val)=r.val
    exact (congrArg (fun d => Fin.cons (α:=fun _ => A) d (Fin.tail r.val)) r.property.symm).trans (Fin.cons_self_tail _)

private theorem row_next {A : Type*} (n : ℕ) (a : A) (v : Fin n → A) (i : Fin (n+1)) :
    Fin.cons (α:=fun _ => A) a v (i+1)=Fin.snoc (α:=fun _ => A) v a i := by
  induction i using Fin.lastCases with
  | last => simp
  | cast j => rw [Fin.coeSucc_eq_succ]; simp

/-- A diagonal entry of the physical transfer power counts complete periodic
colourings with the specified bottom vertical word. -/
theorem based_count (x y : ℕ) [NeZero x] [NeZero y] (a : BoundaryRow x) :
    Nat.card (BasedColouring x y a)=(colourTransfer x^y) a a := by
  classical
  cases y with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    let E := colouringRowEquiv x (n+1)
    let R (v : ZMod (n+1) → BoundaryRow x) := ∀ j,RowFilling (v j) (v (j+1))
    let V : BasedColouring x (n+1) a ≃ {t : Σ r : ZMod (n+1) → BoundaryRow x,R r // t.1 0=a} :=
      E.subtypeEquiv (fun _ => Iff.rfl)
    let U := V.trans (Equiv.subtypeSigmaEquiv R (fun v => v 0=a))
    rw [Nat.card_congr U,Nat.card_sigma,entry_paths]
    calc
      _ = ∑ v : Fin n → BoundaryRow x,Nat.card (R (Fin.cons a v)) :=
        (Equiv.sum_comp (basedRows n a) (fun r => Nat.card (R r.val))).symm
      _ = _ := ?_
    apply Finset.sum_congr rfl
    intro v _
    rw [Nat.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    change Nat.card (RowFilling (Fin.cons (α:=fun _ => BoundaryRow x) a v i) (Fin.cons (α:=fun _ => BoundaryRow x) a v ((show Fin (n+1) from i)+1)))=_
    rw [row_next]
    rfl

theorem padding_large_fibre {A B : Type*} [Finite A] [Fintype B] [Nonempty B] (f : A → B) :
    ∃ b,Nat.card A≤Nat.card B*Nat.card {a // f a=b} := by
  classical
  let n (b : B) := Nat.card {a // f a=b}
  obtain ⟨b,_,hb⟩ := Finset.exists_max_image Finset.univ n Finset.univ_nonempty
  refine ⟨b,?_⟩
  rw [←Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  exact (Finset.sum_le_sum (fun i hi => hb i hi)).trans (by simp [n,Nat.card_eq_fintype_card])

def sideSeam {x y : ℕ} (c : Colouring x y) : ZMod y → Fin 3 := fun j => c.val ((0,j),1)

theorem large_crystalline_seam (k y : ℕ) [NeZero (3*k)] [NeZero y] :
    ∃ s : ZMod y → Fin 3,(colourTransfer (3*k)^y) (phaseWord k 0) (phaseWord k 0)≤
      3^y*Nat.card {c : BasedColouring (3*k) y (phaseWord k 0) // sideSeam c.val=s} := by
  rw [←based_count]
  simpa using padding_large_fibre (fun c : BasedColouring (3*k) y (phaseWord k 0) => sideSeam c.val)

end Baxter.XYZ.Honeycomb

