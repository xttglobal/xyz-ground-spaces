/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCechCells
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Finsupp.Supported

/-! Explicit regular functions on each product-cover cell and its
trivialized spin-twist section module. -/
noncomputable section
open scoped Classical
namespace Baxter.XYZ.Cech

variable {n : ℕ}

def cellSemigroup (c : Fin n → Option Bool) : AddSubmonoid (LaurentIndex n) where
  carrier := {k | ∀ i,(c i=some false → 0≤k i) ∧ (c i=some true → k i≤0)}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb i
    exact ⟨fun h => add_nonneg ((ha i).1 h) ((hb i).1 h),fun h => add_nonpos ((ha i).2 h) ((hb i).2 h)⟩

abbrev cellRing (c : Fin n → Option Bool) := AddMonoidAlgebra ℂ (cellSemigroup c)

def cellWeight (d : LaurentIndex n) (c : Fin n → Option Bool) : LaurentIndex n :=
  fun i => if c i=some true then d i else 0

private theorem allowed_ofFn (a : Fin n → Axis) (c : Fin n → Option Bool) :
    cellAllowed (List.ofFn a) (List.ofFn c) ↔
      ∀ i,(c i=some false → 0≤(a i).exponent) ∧ (c i=some true → (a i).exponent≤(a i).twist) := by
  induction n with
  | zero => simp [cellAllowed]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,Fin.forall_fin_succ]
    cases h : c 0 with
    | none => simpa only [cellAllowed,reduceCtorEq,false_implies,and_self,true_and] using ih (fun i => a i.succ) (fun i => c i.succ)
    | some b => cases b <;> simp [cellAllowed,ih]

theorem cellWeight_support (d k : LaurentIndex n) (c : Fin n → Option Bool) :
    cellAllowed (axesAt d k) (List.ofFn c) ↔ k-cellWeight d c∈cellSemigroup c := by
  rw [axesAt,allowed_ofFn]
  change (∀ i,(c i=some false → 0≤k i) ∧ (c i=some true → k i≤d i)) ↔ _
  constructor
  · intro h i
    constructor
    · intro e
      simpa [cellWeight,e] using (h i).1 e
    · intro e
      simpa [cellWeight,e] using (h i).2 e
  · intro h i
    constructor
    · intro e
      simpa [cellWeight,e] using (h i).1 e
    · intro e
      simpa [cellWeight,e] using (h i).2 e

private def cellExponents (d : LaurentIndex n) (c : Fin n → Option Bool) :=
  {k : LaurentIndex n | cellAllowed (axesAt d k) (List.ofFn c)}

private def characterShift (d : LaurentIndex n) (c : Fin n → Option Bool) :
    cellExponents d c ≃ cellSemigroup c where
  toFun k := ⟨k.val-cellWeight d c,(cellWeight_support d k.val c).mp k.property⟩
  invFun k := ⟨k.val+cellWeight d c,(cellWeight_support d _ c).mpr (by simp)⟩
  left_inv k := Subtype.ext (sub_add_cancel _ _)
  right_inv k := Subtype.ext (add_sub_cancel_right _ _)

private theorem cell_supported (d : LaurentIndex n) (c : Fin n → Option Bool) :
    cellLaurent d (List.ofFn c)=Finsupp.supported ℂ ℂ (cellExponents d c) := by
  ext v
  rw [Finsupp.mem_supported]
  change (∀ k,¬cellAllowed (axesAt d k) (List.ofFn c) → v k=0) ↔ _
  constructor
  · intro h k hk
    by_contra H
    exact (Finsupp.mem_support_iff.mp hk) (h k H)
  · intro h k hk
    apply Finsupp.notMem_support_iff.mp
    exact fun hm => hk (h hm)

def trivializeCell (d : LaurentIndex n) (c : Fin n → Option Bool) :
    cellLaurent d (List.ofFn c) ≃ₗ[ℂ] cellRing c :=
  (LinearEquiv.ofEq _ _ (cell_supported d c)).trans
    ((Finsupp.supportedEquivFinsupp (M:=ℂ) (R:=ℂ) (cellExponents d c)).trans
      ((Finsupp.domLCongr (characterShift d c)).trans (AddMonoidAlgebra.coeffLinearEquiv ℂ).symm))

/-- The ring coefficient after affine trivialization is the original
Laurent coefficient shifted by the chart character of the physical line. -/
theorem trivializeCell_coeff (d : LaurentIndex n) (c : Fin n → Option Bool)
    (v : cellLaurent d (List.ofFn c)) (k : cellSemigroup c) :
    (trivializeCell d c v).coeff k=v.val (k.val+cellWeight d c) := by
  rfl

end Baxter.XYZ.Cech
