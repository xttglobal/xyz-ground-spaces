/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCechExterior

noncomputable section
namespace Baxter.XYZ.Cech.SubsetRows

variable {ι : Type} [Fintype ι] [LinearOrder ι] (K : SubsetRows ι)

/-- Removing a given index from a single exterior basis summand has
its signed physical coefficient. -/
theorem boundary_single_remove (s : Finset ι) (i : ι) (hi : i ∉ s)
    (v : K.term (insert i s)) :
    K.boundary (Pi.single (insert i s) v) s = insertionSign s i • K.row s i hi v := by
  classical
  rw [K.boundary_apply,Finset.sum_eq_single i]
  · simp [summand,hi]
  · intro j _ hji
    by_cases hj : j∈s
    · simp [summand,hj]
    · have hne : insert j s ≠ insert i s := by
        intro he
        have hm : j ∈ insert i s := he ▸ Finset.mem_insert_self j s
        simp [hji,hj] at hm
      simp [summand,hj,Pi.single_eq_of_ne hne]
  · simp

/-- A source has no other physical image outside its one-removal neighbours. -/
theorem boundary_single_other (s t : Finset ι) (v : K.term t)
    (h : ∀ j ∉ s, insert j s ≠ t) : K.boundary (Pi.single t v) s = 0 := by
  classical
  rw [K.boundary_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j ∈ s
  · simp [summand,hj]
  · simp [summand,hj,Pi.single_eq_of_ne (h j hj)]

end Baxter.XYZ.Cech.SubsetRows
