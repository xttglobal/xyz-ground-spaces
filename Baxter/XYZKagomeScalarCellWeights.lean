/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeScalarCoefficients
import Baxter.XYZKagomeScalarInsertion

/-! Support of the physical scalar and its two exterior insertion
homotopies in the additional spin line on every cubical cell. -/
noncomputable section
namespace Baxter.XYZ.Cech
open LocalKoszul

variable {n k x y : ℕ} (e : Fin n ≃ Edge x y) (index : Fin k ≃ PhysicalRowIndex x y)

theorem cellLaurent_mul (d b : LaurentIndex n) (c : Fin n → Option Bool) (u v : TorusAlgebra n)
    (hu : u.coeff∈cellLaurent d (List.ofFn c)) (hv : v.coeff∈cellLaurent b (List.ofFn c)) :
    (u*v).coeff∈cellLaurent (d+b) (List.ofFn c) := by
  have refl : Refines c c := fun _ _ h => h
  obtain ⟨a,rfl⟩ := (restoreCell_iff d refl u).mp hu
  obtain ⟨t,rfl⟩ := (restoreCell_iff b refl v).mp hv
  apply (restoreCell_iff _ refl _).mpr
  refine ⟨a*t,?_⟩
  have weights : cellWeight (d+b) c=cellWeight d c+cellWeight b c := by
    funext j; by_cases h : c j=some true <;> simp [cellWeight,h]
  simp only [restoreCell,weights,spinCharacter_add,map_mul]
  ring

theorem chart_weight_regular (b : Bool) (c : Fin n → Option Bool) (d : LaurentIndex n) (p : ChartRing x y) :
    (spinCharacter (if b then d else 0)*chartLaurentMap e b p).coeff∈
      cellLaurent d (List.ofFn (principalCell b c)) := by
  have h : Refines (uniformCell b) (principalCell b c) := by
    intro i s hs
    cases hc : c i with
    | none => simp [principalCell,hc] at hs
    | some t => cases b <;> cases t <;> simp_all [principalCell,uniformCell]
  apply (restoreCell_iff d h _).mpr
  refine ⟨characterInclusion (refines_inclusion h) (cellCoordinates e (uniformCell b) p),?_⟩
  rw [restore_restriction d (uniformCell b) h _,restoreCell,uniformCell_weight,chart_uniform_embedding]

theorem both_chart_regular (d : LaurentIndex n) (c : Fin n → Option Bool) (v : TorusAlgebra n)
    (hl : v.coeff∈cellLaurent d (List.ofFn (principalCell false c)))
    (hr : v.coeff∈cellLaurent d (List.ofFn (principalCell true c))) :
    v.coeff∈cellLaurent d (List.ofFn c) := by
  intro j bad
  by_contra nz
  have H (s : Bool) : cellAllowed (axesAt d j) (List.ofFn (principalCell s c)) := by
    by_contra h
    cases s
    · exact nz (hl j h)
    · exact nz (hr j h)
  apply bad
  apply (cellWeight_support _ _ _).mpr
  intro i
  constructor
  · intro hi
    have hh : principalCell false c i=some false := by simp [principalCell,hi]
    simpa [cellWeight,hh,hi] using (((cellWeight_support _ _ _).mp (H false) i).1 hh)
  · intro hi
    have hh : principalCell true c i=some true := by simp [principalCell,hi]
    simpa [cellWeight,hh,hi] using (((cellWeight_support _ _ _).mp (H true) i).2 hh)

theorem chart_homotopy_regular (c : Fin n → Option Bool) (p : Fin k → TorusAlgebra n)
    (hp : ∀ i,(p i).coeff∈cellLaurent (homotopyWeight e index i) (List.ofFn c))
    (v : RawArray n k) (hv : rawAllowed e index c v) :
    ∀ S,((scalarHomotopy p v) S).coeff∈cellLaurent (spinTwist e index S+(fun _ => 1)) (List.ofFn c) := by
  intro S
  simp only [scalarHomotopy,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,Pi.smul_apply,
    AddMonoidAlgebra.coeff_sum]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i∈S
  · let T := S.erase i
    have ix : i∉T := Finset.notMem_erase _ _
    have elem : insert i T=S := Finset.insert_erase hi
    have ht := spinTwist_insert e index T i ix
    rw [elem] at ht
    have weight : homotopyWeight e index i+spinTwist e index T=spinTwist e index S+(fun _ => 1) := by
      rw [ht]; funext j
      change (1-(rowWidth e (index i).1 j:ℤ))+(spinTwist e index S j+(rowWidth e (index i).1 j:ℤ))=_
      change _=spinTwist e index S j+1
      ring
    have H := cellLaurent_mul _ _ c (p i) (v T) (hp i) (hv T)
    rw [weight] at H
    have hs : exteriorSign (R:=TorusAlgebra n) T i=algebraMap ℂ _ (insertionSign T i) := by
      rw [exteriorSign,insertionSign,map_pow,map_neg,map_one]
    change (p i*insertGenerator i v S).coeff∈_
    rw [insertGenerator,if_pos hi]
    change (p i*(exteriorSign T i*v T)).coeff∈_
    rw [mul_left_comm,hs,←Algebra.smul_def,AddMonoidAlgebra.coeff_smul]
    exact (cellLaurent _ _).smul_mem _ H
  · change (p i*insertGenerator i v S).coeff∈_
    simp [insertGenerator,hi]

end Baxter.XYZ.Cech
