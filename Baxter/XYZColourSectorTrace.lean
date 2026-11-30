/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourTiling

noncomputable section
open Matrix
namespace Baxter.XYZ.Honeycomb

/-- The sector of vertical rows with even populations of all three colours. -/
abbrev EvenRow (x : ℕ) [NeZero x] := {v : BoundaryRow x // ∀ a,Even (rowMultiplicity v a)}

def evenTransfer (x : ℕ) [NeZero x] : Matrix (EvenRow x) (EvenRow x) ℕ :=
  (colourTransfer x).submatrix Subtype.val Subtype.val

private theorem cut_even {x y : ℕ} [NeZero x] [NeZero y] (c : EvenColouring x y) (j : ZMod y) :
    ∀ a,Even (rowMultiplicity ((colouringRowEquiv x y c.val).1 j) a) := by
  let r := colouringRowEquiv x y c.val
  have h (t : ℕ) (a : Fin 3) : rowMultiplicity (r.1 (t:ZMod y)) a=rowMultiplicity (bottom c.val) a := by
    induction t with
    | zero => rw [Nat.cast_zero]; rfl
    | succ t ih =>
      rw [Nat.cast_succ,←filling_conserves (r.2 (t:ZMod y)) a,ih]
  intro a
  rw [←ZMod.natCast_zmod_val j]
  change Even (rowMultiplicity (r.1 (j.val:ZMod y)) a)
  rw [h]
  exact c.property a

private def evenEquiv (x y : ℕ) [NeZero x] [NeZero y] :
    EvenColouring x y ≃ Σ v : ZMod y → EvenRow x,∀ j,RowFilling (v j).val (v (j+1)).val where
  toFun c := ⟨fun j => ⟨(colouringRowEquiv x y c.val).1 j,cut_even c j⟩,(colouringRowEquiv x y c.val).2⟩
  invFun v := ⟨(colouringRowEquiv x y).symm ⟨fun j => (v.1 j).val,v.2⟩,(v.1 0).property⟩
  left_inv c := Subtype.ext ((colouringRowEquiv x y).symm_apply_apply c.val)
  right_inv v := by rcases v with ⟨v,p⟩; rfl

theorem even_colouring_trace (x y : ℕ) [NeZero x] [NeZero y] :
    Nat.card (EvenColouring x y)=((evenTransfer x)^y).trace := by
  classical
  rw [Nat.card_congr (evenEquiv x y),Nat.card_sigma,←cyclic_matrix_trace]
  exact Finset.sum_congr rfl (fun _ _ => Nat.card_pi)

/-- Physical colourings of each rectangular period are controlled by a
finite trace of the physical even-sector transfer at six times that width. -/
theorem colour_count_even_trace (x y : ℕ) [NeZero x] [NeZero y] :
    (Nat.card (Colouring x y))^6≤(3^y*(x+1)^3)^6*((evenTransfer (6*x))^y).trace := by
  rw [←even_colouring_trace]
  exact colour_count_even_tiling x y

end Baxter.XYZ.Honeycomb
