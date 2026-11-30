/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeRefinementCells
import Baxter.XYZKagomeSubsetKoszul

noncomputable section
namespace Baxter.XYZ.Cech

variable {n k x y : ℕ}

def exteriorScalar {V : Type*} [Zero V] (v : V) (s : Finset (Fin k)) : V :=
  if s=∅ then v else 0

def exteriorLinear {V : Type*} [AddCommMonoid V] (p : Fin k → V) (s : Finset (Fin k)) : V :=
  if s.card=1 then ∑ i ∈ s,p i else 0

theorem exteriorScalar_insert {V : Type*} [Zero V] (v : V) (s : Finset (Fin k)) (i : Fin k) :
    exteriorScalar v (insert i s)=0 := by simp [exteriorScalar]

theorem exteriorLinear_insert {V : Type*} [AddCommMonoid V] (p : Fin k → V) (s : Finset (Fin k))
    (i : Fin k) (hi : i∉s) : exteriorLinear p (insert i s)=exteriorScalar (p i) s := by
  by_cases hs : s=∅
  · subst s; simp [exteriorLinear,exteriorScalar]
  · simp [exteriorLinear,exteriorScalar,Finset.card_insert_of_notMem hi,hs]

theorem exteriorScalar_sub {V : Type*} [AddCommGroup V] (a b : V) :
    exteriorScalar (k:=k) (a-b)=exteriorScalar a-exteriorScalar b := by
  funext s
  by_cases h : s=∅ <;> simp [exteriorScalar,h]

open LocalKoszul

variable {R : Type*} [CommRing R]

theorem scalar_arrayD (q : Fin k → R) (v : R) : arrayD q (exteriorScalar v)=0 := by
  funext s
  simp [arrayD,arrayTerm,exteriorScalar_insert]

theorem linear_arrayD (q h : Fin k → R) :
    arrayD q (exteriorLinear h)=exteriorScalar (∑ i,q i*h i) := by
  funext s
  by_cases hs : s=∅
  · subst s
    simp [arrayD,arrayTerm,exteriorLinear,exteriorScalar]
  · rw [exteriorScalar,if_neg hs]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i∈s
    · simp [arrayTerm,hi]
    · simp [arrayTerm,hi,exteriorLinear_insert _ _ _ hi,exteriorScalar,hs]

end Baxter.XYZ.Cech
