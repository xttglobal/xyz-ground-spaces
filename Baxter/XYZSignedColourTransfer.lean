/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourStripSigns

noncomputable section
open Matrix
namespace Baxter.XYZ.Honeycomb

def signValue (a : ZMod 2) : ℤ := if a=0 then 1 else -1

private theorem sign_add (a b : ZMod 2) : signValue (a+b)=signValue a*signValue b :=
  (by decide : ∀ i j,signValue (i+j)=signValue i*signValue j) a b

private theorem sign_sum {I : Type*} (s : Finset I) (a : I → ZMod 2) :
    signValue (∑ i ∈ s,a i)=∏ i ∈ s,signValue (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [signValue]
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,sign_add,ih]

/-- Matrix entry of the identity minus the colour transposition at one strip vertex. -/
def antisymmetricVertex (b v d w : Fin 3) : ℤ :=
  (if d=b ∧ w=v then 1 else 0)-(if w=b ∧ d=v then 1 else 0)

private def legal (b v d w : Fin 3) :=
  b≠v ∧ ((v=w ∧ d=b) ∨ (w=b ∧ d=v))

private theorem vertex_entry : ∀ b v d w : Fin 3, antisymmetricVertex b v d w =
    if b≠v ∧ ((v=w ∧ d=b) ∨ (w=b ∧ d=v)) then signValue (if v=w then 0 else 1) else 0 := by decide

def boundaryTwist {x : ℕ} (v : BoundaryRow x) (a : Fin 3) :=
  ((boundaryWord v).map (fun c => if c=a then (1:ZMod 2) else 0)).sum

/-- Periodic contraction of identity-minus-transposition vertices with the
occupation twist at the horizontal cut. -/
def antisymmetricTransfer (x : ℕ) [NeZero x] : Matrix (BoundaryRow x) (BoundaryRow x) ℤ :=
  Matrix.of fun v w => ∑ b : BoundaryRow x,signValue (boundaryTwist v (b 0))*
    ∏ i,antisymmetricVertex (b i) (v i) (b (i+1)) (w i)

theorem physical_transfer_signed (x : ℕ) [NeZero x] (v w : BoundaryRow x) :
    (colourTransfer x v w:ℤ) = signValue (inversionParity (boundaryWord v))*
      signValue (inversionParity (boundaryWord w))*antisymmetricTransfer x v w := by
  classical
  let P (b : BoundaryRow x) := ∀ i,legal (b i) (v i) (b (i+1)) (w i)
  have card : (colourTransfer x v w:ℤ)=∑ b : BoundaryRow x,if P b then (1:ℤ) else 0 := by
    change (Nat.card (RowFilling v w):ℤ)=_
    rw [Nat.card_congr (fillingLoopEquiv v w)]
    change (Nat.card {b : BoundaryRow x // P b}:ℤ)=_
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype]
    rw [←Finset.sum_filter]
    simp
  rw [card]
  change _=_*∑ b : BoundaryRow x,signValue (boundaryTwist v (b 0))*
    ∏ i,antisymmetricVertex (b i) (v i) (b (i+1)) (w i)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : P b
  · rw [if_pos h]
    have product : (∏ i,antisymmetricVertex (b i) (v i) (b (i+1)) (w i))=signValue (exchangeParity v w) := by
      rw [exchangeParity_sum,sign_sum]
      exact Finset.prod_congr rfl fun i _ => (vertex_entry _ _ _ _).trans (if_pos (h i))
    let p := (fillingLoopEquiv v w).symm ⟨b,h⟩
    have par : exchangeParity v w=inversionParity (boundaryWord v)+inversionParity (boundaryWord w)+
        boundaryTwist v (b 0) := strip_exchange_sign p
    rw [product,par]
    exact (by decide : ∀ a c d : ZMod 2,(1:ℤ)=signValue a*signValue c*(signValue d*signValue (a+c+d))) _ _ _
  · have bad : ∃ i,¬legal (b i) (v i) (b (i+1)) (w i) := not_forall.mp h
    obtain ⟨i,hi⟩ := bad
    rw [if_neg h,Finset.prod_eq_zero (Finset.mem_univ i) ((vertex_entry _ _ _ _).trans (if_neg hi)),mul_zero,mul_zero]

end Baxter.XYZ.Honeycomb
