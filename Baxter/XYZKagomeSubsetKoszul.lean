/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeRegularKoszul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Embedding

/-! Subset coefficients in the ordered recursive Koszul complex. -/
noncomputable section
namespace Baxter.XYZ.LocalKoszul

variable {R : Type*} [CommRing R]

def arrayComplex : {k : ℕ} → (Fin k → R) → Augmented R
  | 0, _ => .point R
  | _+1, f => (arrayComplex (fun i => f i.succ)).adjoin (f 0)

theorem arrayComplex_eq {k : ℕ} (f : Fin k → R) : arrayComplex f=complex R (List.ofFn f) := by
  induction k with
  | zero => simp [arrayComplex,complex]
  | succ n ih => rw [List.ofFn_succ,complex,arrayComplex,ih]

abbrev ExteriorArray (k : ℕ) (R : Type*) := Finset (Fin k) → R

private def up {k : ℕ} (s : Finset (Fin k)) := s.map (Fin.succEmb k)
private def down {k : ℕ} (s : Finset (Fin (k+1))) := Finset.univ.filter (fun i : Fin k => i.succ∈s)

private theorem mem_up {k : ℕ} (s : Finset (Fin k)) (i : Fin k) : i.succ∈up s ↔ i∈s := by
  change Fin.succEmb k i∈s.map (Fin.succEmb k) ↔ _
  exact Finset.mem_map' _

private theorem zero_not_up {k : ℕ} (s : Finset (Fin k)) : (0 : Fin (k+1))∉up s := by
  simp [up,Finset.mem_map]

private theorem recover {k : ℕ} (s : Finset (Fin (k+1))) :
    (if 0∈s then insert 0 (up (down s)) else up (down s))=s := by
  ext i
  induction i using Fin.cases with
  | zero => by_cases h : 0∈s <;> simp [h,zero_not_up]
  | succ i => by_cases h : 0∈s <;> simp [h,mem_up,down]

def splitArray (k : ℕ) : ExteriorArray (k+1) R ≃ₗ[R] ExteriorArray k R × ExteriorArray k R where
  toFun v := (fun s => v (up s), fun s => v (insert 0 (up s)))
  invFun v s := if 0∈s then v.2 (down s) else v.1 (down s)
  left_inv v := by
    funext s
    by_cases h : 0∈s <;> simpa only [h,if_true,if_false] using congrArg v (recover s)
  right_inv v := by
    have h (s : Finset (Fin k)) : down (up s)=s := by ext i; simp [down,mem_up]
    have h' (s : Finset (Fin k)) : down (insert 0 (up s))=s := by ext i; simp [down,mem_up]
    apply Prod.ext <;> funext s <;> simp [zero_not_up,h,h']
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def arrayEquiv : {k : ℕ} → (f : Fin k → R) → ExteriorArray k R ≃ₗ[R] (arrayComplex f).V
  | 0,_ => {
    toFun := (· ∅), invFun := fun r _ => r,
    left_inv := fun _ => funext (fun s => congrArg _ (Subsingleton.elim ∅ s))
    right_inv := fun _ => rfl, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  | n+1,f => (splitArray n).trans ((arrayEquiv (fun i => f i.succ)).prodCongr (arrayEquiv (fun i => f i.succ)))

def arrayTerm {k : ℕ} (f : Fin k → R) (v : ExteriorArray k R) (s : Finset (Fin k)) (i : Fin k) : R :=
  if i∈s then 0 else (-1:R)^(s.filter (· < i)).card*f i*v (insert i s)

def arrayD {k : ℕ} (f : Fin k → R) (v : ExteriorArray k R) (s : Finset (Fin k)) : R := ∑ i,arrayTerm f v s i

private theorem tail_count {k : ℕ} (s : Finset (Fin k)) (i : Fin k) :
    ((up s).filter (· < i.succ)).card=(s.filter (· < i)).card := by
  simp [up,Finset.filter_map]

private theorem split_low {k : ℕ} (f : Fin (k+1) → R) (v : ExteriorArray (k+1) R) (s : Finset (Fin k)) :
    arrayD f v (up s)=arrayD (fun i => f i.succ) (fun t => v (up t)) s+f 0*v (insert 0 (up s)) := by
  rw [arrayD,Fin.sum_univ_succ,add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have hi : up (insert i s)=insert i.succ (up s) := Finset.map_insert _ _ _
    simp [arrayTerm,mem_up,tail_count,hi]
  · simp [arrayTerm,zero_not_up]

private theorem split_high {k : ℕ} (f : Fin (k+1) → R) (v : ExteriorArray (k+1) R) (s : Finset (Fin k)) :
    arrayD f v (insert 0 (up s)) = -arrayD (fun i => f i.succ) (fun t => v (insert 0 (up t))) s := by
  rw [arrayD,arrayD,Fin.sum_univ_succ,←Finset.sum_neg_distrib]
  simp only [arrayTerm,Finset.mem_insert_self,if_true,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  have hi : up (insert i s)=insert i.succ (up s) := Finset.map_insert _ _ _
  by_cases h : i∈s
  · simp [mem_up,h]
  · simp [Finset.filter_insert,mem_up,h,tail_count,zero_not_up,hi,pow_succ]
    rw [Finset.insert_comm]

/-- The scalar multiplication rows in the recursive chart differential
have exactly the alternating deletion coefficients of the subset model. -/
theorem arrayEquiv_d {k : ℕ} (f : Fin k → R) (v : ExteriorArray k R) :
    (arrayComplex f).D (arrayEquiv f v)=arrayEquiv f (arrayD f v) := by
  induction k with
  | zero => change (0:R) = ∑ i : Fin 0,arrayTerm f v ∅ i; simp
  | succ k ih =>
    apply Prod.ext
    · change (arrayComplex (fun i => f i.succ)).D (arrayEquiv _ (fun s => v (up s))) +
        f 0 • arrayEquiv _ (fun s => v (insert 0 (up s)))=arrayEquiv _ (fun s => arrayD f v (up s))
      rw [ih,←map_smul,←map_add]
      exact congrArg (arrayEquiv _) (funext (fun s => (split_low f v s).symm))
    · change -((arrayComplex (fun i => f i.succ)).D (arrayEquiv _ (fun s => v (insert 0 (up s)))))=
        arrayEquiv _ (fun s => arrayD f v (insert 0 (up s)))
      rw [ih,←map_neg]
      exact congrArg (arrayEquiv _) (funext (fun s => (split_high f v s).symm))

end Baxter.XYZ.LocalKoszul
