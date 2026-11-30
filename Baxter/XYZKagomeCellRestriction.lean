/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCellLocalization
import Baxter.XYZKagomeCechCellRows

/-! Laurent representations of line-bundle restrictions in one common
trivialization on a cubical cell and each of its principal refinements. -/
noncomputable section
open scoped Classical
namespace Baxter.XYZ.Cech

variable {n : ℕ}

def Refines (c t : Fin n → Option Bool) := ∀ i b,t i=some b → c i=some b

theorem principal_refines (b : Bool) (c : Fin n → Option Bool) : Refines c (principalCell b c) := by
  intro i a h
  unfold principalCell at h
  split_ifs at h
  exact h

theorem refines_inclusion {c t : Fin n → Option Bool} (h : Refines c t) : cellSemigroup c≤cellSemigroup t :=
  fun _ ha i => ⟨fun hi => (ha i).1 (h i false hi),fun hi => (ha i).2 (h i true hi)⟩

private def weightDifference (d : LaurentIndex n) {c t : Fin n → Option Bool} (h : Refines c t) :
    cellSemigroup t := ⟨cellWeight d t-cellWeight d c,fun i => by
    constructor
    · intro ht
      simp [cellWeight,ht,h i false ht]
    · intro ht
      simp [cellWeight,ht,h i true ht]⟩

private def weightCharacter (d : LaurentIndex n) {c t : Fin n → Option Bool} (h : Refines c t) : (cellRing t)ˣ :=
  Units.mkOfMulEqOne (AddMonoidAlgebra.single (weightDifference d h) 1)
    (AddMonoidAlgebra.single (weightDifference (-d) h) 1) (by
      rw [AddMonoidAlgebra.single_mul_single,one_mul]
      have eq : weightDifference d h+weightDifference (-d) h=0 := by
        apply Subtype.ext
        funext i
        change ((if t i=some true then d i else 0)-(if c i=some true then d i else 0))+
          ((if t i=some true then -d i else 0)-(if c i=some true then -d i else 0))=0
        split_ifs <;> ring
      rw [eq]
      rfl)

def restrictTrivialization (d : LaurentIndex n) {c t : Fin n → Option Bool} (h : Refines c t) :
    cellLaurent d (List.ofFn t) ≃ₗ[ℂ] cellRing t :=
  (trivializeCell d t).trans ((LinearEquiv.smulOfUnit (R:=cellRing t) (M:=cellRing t) (weightCharacter d h)).restrictScalars ℂ)

theorem restrictTrivialization_read (d : LaurentIndex n) {c t : Fin n → Option Bool} (h : Refines c t)
    (v : cellLaurent d (List.ofFn t)) (k : LaurentIndex n) :
    (cellEmbedding t (restrictTrivialization d h v)).coeff k = v.val (k+cellWeight d c) := by
  change (cellEmbedding t (AddMonoidAlgebra.single (weightDifference d h) 1*trivializeCell d t v)).coeff k=_
  rw [map_mul,show cellEmbedding t (AddMonoidAlgebra.single (weightDifference d h) 1) =
    AddMonoidAlgebra.single (weightDifference d h).val 1 from by simp [cellEmbedding],
    AddMonoidAlgebra.coeff_single_mul_apply,one_mul,cellEmbedding_trivialize]
  congr 1
  change -(cellWeight d t-cellWeight d c)+k+cellWeight d t=k+cellWeight d c
  abel

theorem cellRestriction_read {c t : Fin n → Option Bool} (h : Refines c t) (v : cellRing c) :
    cellEmbedding t (characterInclusion (refines_inclusion h) v)=cellEmbedding c v := by
  induction v using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single a r => simp [characterInclusion,cellEmbedding]

end Baxter.XYZ.Cech
