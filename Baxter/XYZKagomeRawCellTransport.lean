/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCellUnit
import Baxter.XYZKagomeCellSquareRings
import Baxter.XYZKagomeRefinementCells
import Baxter.XYZKagomeRawSquare

/-! Transport from the four localized coordinate rings to homogeneous
Laurent arrays. One trivialization on the original cell is used for
each exterior summand throughout its entire restriction square. -/
noncomputable section
namespace Baxter.XYZ.Cech
open LocalKoszul

variable {n k x y : ℕ}

def spinCharacter (a : LaurentIndex n) : TorusAlgebra n := AddMonoidAlgebra.single a 1

def restoreCell (d : LaurentIndex n) (c t : Fin n → Option Bool) (a : cellRing t) : TorusAlgebra n :=
  spinCharacter (cellWeight d c)*cellEmbedding t a

theorem restoreCell_read (d : LaurentIndex n) (c t : Fin n → Option Bool) (a : cellRing t) (k : LaurentIndex n) :
    (restoreCell d c t a).coeff k=(cellEmbedding t a).coeff (-cellWeight d c+k) := by
  simp [restoreCell,spinCharacter,AddMonoidAlgebra.coeff_single_mul_apply]

theorem restoreCell_injective (d : LaurentIndex n) (c t : Fin n → Option Bool) : Function.Injective (restoreCell d c t) := by
  intro a b eq
  apply cellEmbedding_injective t
  apply AddMonoidAlgebra.coeff_injective
  ext j
  have h := congrArg (fun p : TorusAlgebra n => p.coeff (cellWeight d c+j)) eq
  simpa only [restoreCell_read,neg_add_cancel_left] using h

theorem restoreCell_iff (d : LaurentIndex n) {c t : Fin n → Option Bool} (h : Refines c t) (p : TorusAlgebra n) :
    p.coeff∈cellLaurent d (List.ofFn t) ↔ ∃ a,restoreCell d c t a=p := by
  have lhs (v : cellLaurent d (List.ofFn t)) :
      (restoreCell d c t (restrictTrivialization d h v)).coeff=v.val := by
    ext j
    rw [restoreCell_read,restrictTrivialization_read]
    congr 1
    abel
  constructor
  · intro hp
    exact ⟨restrictTrivialization d h ⟨p.coeff,hp⟩,AddMonoidAlgebra.coeff_injective (lhs _)⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨v,rfl⟩ := (restrictTrivialization d h).surjective a
    rw [lhs]
    exact v.property

theorem restore_restriction (d : LaurentIndex n) (c : Fin n → Option Bool) {u t : Fin n → Option Bool}
    (h : Refines u t) (x : cellRing u) :
    restoreCell d c t (characterInclusion (refines_inclusion h) x)=restoreCell d c u x := by
  rw [restoreCell,restoreCell,cellRestriction_read h x]

variable (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool)

def restoreArray (c t : Fin n → Option Bool) (a : ExteriorArray k (cellRing t)) : RawArray n k :=
  fun s => restoreCell (spinTwist e index s) c t (a s)

theorem restoreArray_injective (c t : Fin n → Option Bool) : Function.Injective (restoreArray e index c t) :=
  fun _ _ h => funext (fun s => restoreCell_injective _ c t (congrFun h s))

theorem restoreArray_iff {c t : Fin n → Option Bool} (h : Refines c t) (v : RawArray n k) :
    rawAllowed e index t v ↔ ∃ a,restoreArray e index c t a=v := by
  constructor
  · intro H
    choose a ha using fun s => (restoreCell_iff (spinTwist e index s) h (v s)).mp (H s)
    exact ⟨a,funext ha⟩
  · rintro ⟨a,rfl⟩ s
    exact (restoreCell_iff (spinTwist e index s) h _).mpr ⟨a s,rfl⟩

private theorem power_local (c : Fin n → Option Bool) (v : Cell x y × Bool) (j : Triple)
    (d d' : LaurentIndex n) (h : d'=addPowers d (rowWidth e v)) :
    cellWeight d' c+(regularMonomial c _ _ (rowPower_le e v j)).val=
      faceExponent (numberedFace e v) j+cellWeight d c := by
  rw [←rowPower_exponent e v j,h]
  funext i
  change (if c i=some true then d i+(rowWidth e v i:ℤ) else 0)+
    ((rowPower e v j i:ℤ)-if c i=some true then (rowWidth e v i:ℤ) else 0)=
    (rowPower e v j i:ℤ)+(if c i=some true then d i else 0)
  split_ifs <;> ring

theorem restore_row (z : ℂ) (c : Fin n → Option Bool) (i : Fin k) (d d' : LaurentIndex n)
    (h : d'=addPowers d (rowWidth e (index i).1)) :
    spinCharacter (cellWeight d' c)*cellEmbedding c (cellRows e c index z i)=
      rawRows e index z i*spinCharacter (cellWeight d c) := by
  rw [cellRows,physical_row_cell_polynomial,rawRows,finite_row_polynomial,map_sum,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [show cellEmbedding c (AddMonoidAlgebra.single (regularMonomial c _ _ (rowPower_le e (index i).1 j))
      (rows z (index i).2 j))=AddMonoidAlgebra.single (regularMonomial c _ _ (rowPower_le e (index i).1 j)).val
      (rows z (index i).2 j) from by simp [cellEmbedding]]
  simp only [spinCharacter,AddMonoidAlgebra.single_mul_single,mul_one,one_mul,power_local e c _ _ _ _ h]

theorem restore_arrayD (z : ℂ) {c t : Fin n → Option Bool} (h : Refines c t) (v : ExteriorArray k (cellRing t)) :
    restoreArray e index c t (arrayD (characterInclusion (refines_inclusion h) ∘ cellRows e c index z) v)=
      rawD e index z (restoreArray e index c t v) := by
  funext s
  change spinCharacter _*cellEmbedding t (∑ i,arrayTerm _ v s i)=∑ i,arrayTerm _ _ s i
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i∈s
  · simp [arrayTerm,hi]
  · simp only [arrayTerm,if_neg hi,Function.comp_apply,map_mul,map_pow,map_neg,map_one]
    rw [cellRestriction_read h (cellRows e c index z i)]
    let a := cellEmbedding t (v (insert i s))
    let w := spinCharacter (cellWeight (spinTwist e index s) c)
    let u := spinCharacter (cellWeight (spinTwist e index (insert i s)) c)
    let r := cellEmbedding c (cellRows e c index z i)
    let q := rawRows e index z i
    have eq : w*r=q*u := restore_row e index z c i _ _ (spinTwist_insert e index s i hi)
    let sgn := (-1 : TorusAlgebra n)^(s.filter (· < i)).card
    change w*(sgn*r*a)=sgn*q*(u*a)
    calc
      w*(sgn*r*a)=sgn*(w*r)*a := by ring
      _=sgn*(q*u)*a := by rw [eq]
      _=sgn*q*(u*a) := by ring

end Baxter.XYZ.Cech
