/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeAmbientDiagonal
import Baxter.XYZCechColumnComponents

noncomputable section
namespace Baxter.XYZ.Cech

variable {n k x y : ℕ} (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool) (z : ℂ)

abbrev foldedFamily := (physicalSubsetRows e index z).family

def foldedD (w : foldedFamily e index z) : foldedFamily e index z := fun S =>
  (-1:ℂ)^S.card • (laurentColumn _).D (w S) + (physicalSubsetRows e index z).boundary w S

private theorem fold_cell_exists (t : ℤ) (w : foldedFamily e index z)
    (p : ℕ) (S : Finset (Fin k)) :
    ∃ v : (laurentColumn (spinTwist e index S)).space, ∀ c : SpinCell, c.length=n →
      sample _ c v=if S.card=p ∧ cellDegree c=(p:ℤ)+t then sample _ c (w S) else 0 := by
  apply sample_onto_cells
  intro c hc
  split
  · exact sample_cellLaurent _ _ _ hc
  · exact Submodule.zero_mem _

/-- Projection from the folded ambient family to one integer total degree.
On each subset and affine cell it keeps precisely q = |S| + t. -/
def foldPart (t : ℤ) (w : foldedFamily e index z) : (physicalColumns e index z).Cochain :=
  fun p S => (fold_cell_exists e index z t w p S).choose

theorem foldPart_read (t : ℤ) (w : foldedFamily e index z)
    (p : ℕ) (S : Finset (Fin k)) (c : SpinCell) (hc : c.length=n) :
    sample _ c (foldPart e index z t w p S) =
      if S.card=p ∧ cellDegree c=(p:ℤ)+t then sample _ c (w S) else 0 :=
  (fold_cell_exists e index z t w p S).choose_spec c hc

theorem foldPart_grade (t : ℤ) (w : foldedFamily e index z) :
    (physicalColumns e index z).grade t (foldPart e index z t w) := by
  intro p S
  constructor
  · apply (cell_cochains_graded _ _ _).mpr
    intro c hc h
    rw [foldPart_read e index z t w p S c hc,if_neg (fun he => h he.2)]
  · intro hs
    apply sample_ext_length
    intro c hc
    change sample _ c (foldPart e index z t w p S) = sample _ c 0
    rw [foldPart_read e index z t w p S c hc,if_neg (fun he => hs he.1),map_zero]

private theorem same_horizontal_sample (w v : foldedFamily e index z) (S : Finset (Fin k)) (c : SpinCell)
    (h : ∀ i ∉ S, sample _ c (w (insert i S)) = sample _ c (v (insert i S))) :
    sample _ c ((physicalSubsetRows e index z).boundary w S) =
      sample _ c ((physicalSubsetRows e index z).boundary v S) := by
  let K := physicalSubsetRows e index z
  rw [K.boundary_apply,K.boundary_apply,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i∈S
  · simp [SubsetRows.summand,hi]
  · simp only [SubsetRows.summand,dif_neg hi,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply,map_smul]
    change insertionSign S i • sample _ c (rowBetween e z _ _ _ _ (spinTwist_insert e index S i hi) _) =
      insertionSign S i • sample _ c (rowBetween e z _ _ _ _ (spinTwist_insert e index S i hi) _)
    rw [sample_rowBetween,sample_rowBetween,h i hi]

theorem foldPart_chain (t : ℤ) (w : foldedFamily e index z) :
    (physicalColumns e index z).D (foldPart e index z t w) =
      foldPart e index z (t+1) (foldedD e index z w) := by
  let T := physicalColumns e index z
  let K := physicalSubsetRows e index z
  let v := foldPart e index z t w
  have gd := T.D_grade (foldPart_grade e index z t w)
  funext p S
  apply sample_ext_length
  intro c hc
  rw [foldPart_read e index z (t+1) _ p S c hc]
  by_cases h : S.card=p ∧ cellDegree c=(p:ℤ)+(t+1)
  · rw [if_pos h]
    change sample _ c ((-1:ℂ)^p • (laurentColumn _).D (v p S)+K.boundary (v (p+1)) S) =
      sample _ c ((-1:ℂ)^S.card • (laurentColumn _).D (w S)+K.boundary w S)
    rw [map_add,map_add,map_smul,map_smul,sample_cell_d _ _ _ hc,sample_cell_d _ _ _ hc,h.1]
    congr 1
    · apply congrArg ((-1:ℂ)^p • ·)
      apply cellBoundary_congr
      intro b hb
      rw [foldPart_read e index z t w p S b (hb.length.trans hc),if_pos]
      have hb' := hb.count
      refine ⟨h.1,?_⟩
      have H := h.2
      unfold cellDegree at H ⊢
      omega
    · apply same_horizontal_sample
      intro i hi
      rw [foldPart_read e index z t w (p+1) (insert i S) c hc,if_pos]
      exact ⟨by rw [Finset.card_insert_of_notMem hi,h.1],by have := h.2; push_cast; omega⟩
  · rw [if_neg h]
    by_cases hs : S.card=p
    · exact (cell_cochains_graded _ _ _).mp (gd p S).1 c hc (fun he => h ⟨hs,he⟩)
    · rw [(gd p S).2 hs,map_zero]

theorem foldPart_zero (t : ℤ) : foldPart e index z t 0=0 := by
  funext p S
  apply sample_ext_length
  intro c hc
  rw [foldPart_read e index z t 0 p S c hc]
  change (if _ then sample _ c 0 else 0) = sample _ c 0
  simp

def foldCycle (t : ℤ) (w : foldedFamily e index z) (hw : foldedD e index z w=0) :
    (physicalColumns e index z).totalCycles t :=
  ⟨foldPart e index z t w,foldPart_grade e index z t w,by
    change (physicalColumns e index z).D (foldPart e index z t w)=0
    rw [foldPart_chain,hw,foldPart_zero]⟩

end Baxter.XYZ.Cech
