/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZSpaces
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
open Matrix
namespace Baxter.XYZ.Honeycomb

abbrev BoundaryRow (x : ℕ) := ZMod x → Fin 3

/-- A row configuration fixes the two in-row edge colours at each cell.
The vertical colours v and w come from the adjacent row boundaries. -/
def RowFilling {x : ℕ} (v w : BoundaryRow x) :=
  {p : BoundaryRow x × BoundaryRow x //
    ∀ i, Function.Injective ![p.1 i,p.2 i,v i] ∧
      Function.Injective ![p.1 i,p.2 (i+1),w i]}

instance {x : ℕ} [NeZero x] (v w : BoundaryRow x) : Finite (RowFilling v w) := by
  unfold RowFilling
  infer_instance

def colourTransfer (x : ℕ) [NeZero x] : Matrix (BoundaryRow x) (BoundaryRow x) ℕ :=
  Matrix.of fun v w => Nat.card (RowFilling v w)

private def cut {x y : ℕ} (c : Colouring x y) (j : ZMod y) (i : ZMod x) := c.val ((i,j),2)

private def cutFilling {x y : ℕ} (c : Colouring x y) (j : ZMod y) :
    RowFilling (cut c j) (cut c (j+1)) := by
  refine ⟨(fun i => c.val ((i,j),0),fun i => c.val ((i,j),1)),fun i => ⟨?_,?_⟩⟩
  · convert c.property ((i,j),false) using 1
    funext d
    fin_cases d <;> rfl
  · convert c.property ((i,j),true) using 1
    funext d
    fin_cases d <;> rfl

private def glue {x y : ℕ} (v : ZMod y → BoundaryRow x) (p : ∀ j,RowFilling (v j) (v (j+1))) :
    Colouring x y := by
  let f (e : Edge x y) := ![(p e.1.2).val.1 e.1.1,(p e.1.2).val.2 e.1.1,v e.1.2 e.1.1] e.2
  refine ⟨f,?_⟩
  rintro ⟨⟨i,j⟩,b⟩
  cases b
  · convert ((p j).property i).1 using 1
    funext d; fin_cases d <;> rfl
  · convert ((p j).property i).2 using 1
    funext d; fin_cases d <;> rfl

/-- Periodic labelled colourings and cyclically compatible row fillings are
in bijection for both rectangular periods, including side two. -/
def colouringRowEquiv (x y : ℕ) :
    Colouring x y ≃ Σ v : ZMod y → BoundaryRow x, ∀ j,RowFilling (v j) (v (j+1)) where
  toFun c := ⟨cut c,cutFilling c⟩
  invFun p := glue p.1 p.2
  left_inv c := by
    apply Subtype.ext
    funext e
    rcases e with ⟨⟨i,j⟩,d⟩
    fin_cases d <;> rfl
  right_inv p := by
    rcases p with ⟨v,p⟩
    rfl

theorem colour_count_partition (x y : ℕ) [NeZero x] [NeZero y] :
    Nat.card (Colouring x y)=∑ v : ZMod y → BoundaryRow x, ∏ j,colourTransfer x (v j) (v (j+1)) := by
  classical
  rw [Nat.card_congr (colouringRowEquiv x y),Nat.card_sigma]
  exact Finset.sum_congr rfl (fun _ _ => Nat.card_pi)

private def pathWeight {S : Type*} (T : Matrix S S ℕ) {n : ℕ} (a b : S) (v : Fin n → S) :=
  ∏ i : Fin (n+1),T (Fin.cons (α:=fun _ => S) a v i) (Fin.snoc (α:=fun _ => S) v b i)

private theorem power_paths {S : Type*} [Fintype S] [DecidableEq S] (T : Matrix S S ℕ) (n : ℕ) (a b : S) :
    (T^(n+1)) a b=∑ v : Fin n → S,pathWeight T a b v := by
  induction n generalizing a with
  | zero =>
    simp [pathWeight,Fin.snoc_zero]
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => S))]
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro c _
    rw [ih,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    change T a c*pathWeight T c b v=pathWeight T a b (Fin.cons c v)
    unfold pathWeight
    conv_rhs => rw [← Fin.cons_snoc_eq_snoc_cons,Fin.prod_univ_succ]
    simp

private theorem next_entry {S : Type*} (n : ℕ) (a : S) (v : Fin n → S) (i : Fin (n+1)) :
    Fin.cons (α:=fun _ => S) a v (i+1)=Fin.snoc (α:=fun _ => S) v a i := by
  induction i using Fin.lastCases with
  | last => simp
  | cast j =>
    have h : j.castSucc+1=j.succ := Fin.coeSucc_eq_succ
    simp [h]

/-- Contraction of a periodic strip with any finite row alphabet. -/
theorem cyclic_matrix_trace {S : Type*} [Fintype S] [DecidableEq S] (T : Matrix S S ℕ)
    (y : ℕ) [NeZero y] :
    (∑ v : ZMod y → S,∏ j,T (v j) (v (j+1)))=(T^y).trace := by
  classical
  cases y with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [Matrix.trace]
    change (∑ v : Fin (n+1) → S, ∏ j : Fin (n+1),T (v j) (v (j+1)))=_
    rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => S))]
    simp only [Fintype.sum_prod_type,Matrix.diag_apply,power_paths]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro v _
    change (∏ i : Fin (n+1),T (Fin.cons (α:=fun _ => S) a v i)
      (Fin.cons (α:=fun _ => S) a v (i+1)))=_
    simp only [next_entry,pathWeight]

/-- The periodic colouring count is the trace of a power of the
nonnegative integer strip transfer matrix. -/
theorem colour_count_trace (x y : ℕ) [NeZero x] [NeZero y] :
    Nat.card (Colouring x y)=((colourTransfer x)^y).trace :=
  (colour_count_partition x y).trans (cyclic_matrix_trace (colourTransfer x) y)

end Baxter.XYZ.Honeycomb
