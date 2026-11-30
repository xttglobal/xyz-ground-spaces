/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourPaddingCounting
import Baxter.XYZColourPaddingPacking
import Baxter.XYZEntropy

noncomputable section
namespace Baxter.XYZ.Honeycomb

/-- A single finite family of equilateral triangle fillings supplies both
the cylinder lower estimate and independent insertions at every sufficiently
large pair of physical torus periods. -/
theorem physical_crystal_tile_bound (k : ℕ) [NeZero (3*k)] (m : ℕ) (hm : 0<m) :
    let L := m*(3*k)
    ∃ F : ℕ,0<F ∧ ((colourTransfer (3*k)^L) (phaseWord k 0) (phaseWord k 0))^m≤
      (3^L)^m*(4^(3*(L+1))*F)^2 ∧ ∀ X Y : ℕ,8≤X → 8≤Y →
      F^(18*packingQuotient X L*packingQuotient Y L)≤Nat.card (Colouring X Y) := by
  classical
  let L := m*(3*k)
  have hk : 0<k := by have := NeZero.ne (3*k); omega
  have hL : 0<L := Nat.mul_pos hm (by omega)
  letI : NeZero L := ⟨hL.ne'⟩
  obtain ⟨a,cap⟩ := triangle_bank_cap L
  let count (a : TriAxes L) := Nat.card (TrianglePatch L a)
  let F := max 1 (count a)
  have bank : Nat.card (TriangleBank L)≤4^(3*(L+1))*F := cap.trans (Nat.mul_le_mul_left _ (le_max_right ..))
  obtain ⟨s,hs⟩ := large_crystalline_seam k L
  let C := Nat.card (CrystalFibre (k:=k) s)
  have hh : C^m≤(4^(3*(L+1))*F)^2 :=
    (slab_bank_count k m hk hm s).trans (Nat.pow_le_pow_left bank 2)
  refine ⟨F,lt_of_lt_of_le (by decide : 0<1) (le_max_left ..),?_,?_⟩
  · have h := Nat.pow_le_pow_left hs m
    rw [mul_pow] at h
    exact h.trans (Nat.mul_le_mul_left _ hh)
  · intro X Y hX hY
    letI : NeZero X := ⟨by omega⟩
    letI : NeZero Y := ⟨by omega⟩
    by_cases g : 1≤count a ∧ 9≤X ∧ 9≤Y
    · rw [show F=count a from max_eq_right g.1]
      exact triangle_packing_bound hL a X Y g.2.1 g.2.2
    · have one : F=1 ∨ packingQuotient X L=0 ∨ packingQuotient Y L=0 := by
        unfold F packingQuotient
        by_cases h : 1≤count a
        · rcases (show X<9 ∨ Y<9 by omega) with small|small
          · exact Or.inr (Or.inl (by simp [Nat.sub_eq_zero_of_le small.le]))
          · exact Or.inr (Or.inr (by simp [Nat.sub_eq_zero_of_le small.le]))
        · exact Or.inl (max_eq_left (by omega))
      change F^(18*packingQuotient X L*packingQuotient Y L)≤Nat.card (Colouring X Y)
      rcases one with h|h|h
      · rw [h,one_pow]
        exact colouringCount_pos X Y
      · rw [h,mul_zero,zero_mul,pow_zero]
        exact colouringCount_pos X Y
      · rw [h,mul_zero,pow_zero]
        exact colouringCount_pos X Y

end Baxter.XYZ.Honeycomb

