/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourTransfer

noncomputable section
open Matrix
namespace Baxter.XYZ.Honeycomb

/-- The horizontal edge colour b is carried unchanged in an unchanged vertical
column. When the vertical colour changes, the two colours exchange places. -/
def HorizontalLoop {x : ℕ} (v w : BoundaryRow x) :=
  {b : BoundaryRow x // ∀ i, b i≠v i ∧
    ((v i=w i ∧ b (i+1)=b i) ∨ (w i=b i ∧ b (i+1)=v i))}

private theorem vertex_rule : ∀ a b d v w : Fin 3,
    Function.Injective ![a,b,v] ∧ Function.Injective ![a,d,w] ↔
    a= -(b+v) ∧ b≠v ∧ ((v=w ∧ d=b) ∨ (w=b ∧ d=v)) := by decide

def fillingLoopEquiv {x : ℕ} (v w : BoundaryRow x) : RowFilling v w ≃ HorizontalLoop v w where
  toFun p := ⟨p.val.2,fun i => ((vertex_rule _ _ _ _ _).mp (p.property i)).2⟩
  invFun b := ⟨(fun i => -(b.val i+v i),b.val),fun i => (vertex_rule _ _ _ _ _).mpr ⟨rfl,b.property i⟩⟩
  left_inv p := Subtype.ext (Prod.ext (funext fun i => ((vertex_rule _ _ _ _ _).mp (p.property i)).1.symm) rfl)
  right_inv _ := rfl

def rowMultiplicity {x : ℕ} [NeZero x] (v : BoundaryRow x) (j : Fin 3) : ℕ :=
  ∑ i, if v i=j then 1 else 0

theorem filling_conserves {x : ℕ} [NeZero x] {v w : BoundaryRow x} (p : RowFilling v w) (j : Fin 3) :
    rowMultiplicity v j=rowMultiplicity w j := by
  let b := fillingLoopEquiv v w p
  let I (c : Fin 3) : ℕ := if c=j then 1 else 0
  have h (i : ZMod x) : I (v i)+I (b.val i)=I (w i)+I (b.val (i+1)) := by
    rcases (b.property i).2 with ⟨h,h'⟩ | ⟨h,h'⟩
    · rw [h,h']
    · rw [h,h',add_comm]
  have H := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => h i)
  simp only [Finset.sum_add_distrib] at H
  have shift : (∑ i : ZMod x,I (b.val (i+1)))=∑ i,I (b.val i) :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod x)) (I ∘ b.val)
  rw [shift] at H
  exact Nat.add_right_cancel H

theorem transfer_sector_zero {x : ℕ} [NeZero x] (v w : BoundaryRow x) (j : Fin 3)
    (h : rowMultiplicity v j≠rowMultiplicity w j) : colourTransfer x v w=0 := by
  haveI : IsEmpty (RowFilling v w) := ⟨fun p => h (filling_conserves p j)⟩
  exact Nat.card_of_isEmpty

end Baxter.XYZ.Honeycomb
