/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKoszulIncidence

namespace Baxter.XYZ.Cech

open KoszulIncidence

variable {x y : ℕ}

/-- Translation from a black cell to its white neighbour in direction d. -/
def offset (d : Fin 3) : Cell x y := ![0,(-1,0),(0,-1)] d

theorem whiteEnd_eq_offset (u : Cell x y) (d : Fin 3) :
    whiteEnd (u,d) = u + offset d := by
  fin_cases d <;> simp [whiteEnd, offset, Matrix.cons_val, Prod.add_def, sub_eq_add_neg]

private theorem offset_injective (hx : 2 ≤ x) (hy : 2 ≤ y) :
    Function.Injective (offset (x := x) (y := y)) := by
  letI : Nontrivial (ZMod x) := ZMod.nontrivial_iff.mpr (by omega)
  letI : Nontrivial (ZMod y) := ZMod.nontrivial_iff.mpr (by omega)
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [offset, Matrix.cons_val, Prod.ext_iff]

/-- Black cells whose neighbour of direction d belongs to the white set W. -/
def neighbours (W : Finset (Cell x y)) (d : Fin 3) : Finset (Cell x y) :=
  W.map (Equiv.addRight (offset d)).symm.toEmbedding

@[simp] theorem mem_neighbours (W : Finset (Cell x y)) (d : Fin 3) (u : Cell x y) :
    u ∈ neighbours W d ↔ u + offset d ∈ W := by
  rw [neighbours, Finset.mem_map_equiv]
  rfl

@[simp] theorem card_neighbours (W : Finset (Cell x y)) (d : Fin 3) :
    (neighbours W d).card = W.card := Finset.card_map _

def outgoing (B W : Finset (Cell x y)) (d : Fin 3) := B \ neighbours W d
def incoming (B W : Finset (Cell x y)) (d : Fin 3) := neighbours W d \ B

/-- Number of the torus edges crossing a two-colour vertex cut. -/
def boundarySize (B W : Finset (Cell x y)) : ℕ :=
  ∑ d, ((outgoing B W d).card + (incoming B W d).card)

private theorem balance (B W : Finset (Cell x y)) (d : Fin 3) :
    (outgoing B W d).card + W.card = (incoming B W d).card + B.card := by
  calc
    _ = (B ∪ neighbours W d).card := by simpa [outgoing] using Finset.card_sdiff_add_card B (neighbours W d)
    _ = (neighbours W d ∪ B).card := by rw [Finset.union_comm]
    _ = _ := (Finset.card_sdiff_add_card (neighbours W d) B).symm

private theorem same_of_empty (B W : Finset (Cell x y)) (d : Fin 3)
    (ho : (outgoing B W d).card = 0) (hi : (incoming B W d).card = 0) :
    ∀ u, u ∈ B ↔ u + offset d ∈ W := by
  have h₁ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp ho)
  have h₂ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hi)
  intro u
  exact (show u ∈ B ↔ u ∈ neighbours W d from ⟨fun h => h₁ h, fun h => h₂ h⟩).trans
    (mem_neighbours W d u)

/-- If two directions match perfectly, a third direction cannot have exactly
one outgoing crossing. Translation by the difference of the good directions
preserves the outgoing set and has no fixed point. -/
private theorem no_single_crossing (hx : 2 ≤ x) (hy : 2 ≤ y)
    (B W : Finset (Cell x y)) {i j d : Fin 3} (hij : i ≠ j)
    (hi : ∀ u, u ∈ B ↔ u + offset i ∈ W) (hj : ∀ u, u ∈ B ↔ u + offset j ∈ W)
    (h : (outgoing B W d).card = 1) : False := by
  let t : Cell x y := offset j - offset i
  have hB (u : Cell x y) : u+t ∈ B ↔ u ∈ B := by
    have he : u+t+offset i = u+offset j := by dsimp [t]; abel
    rw [hi (u+t), he, ← hj u]
  have hW (u : Cell x y) : u+t ∈ W ↔ u ∈ W := by
    have h₁ := hi (u-offset i+t)
    have h₂ := hi (u-offset i)
    have he : u-offset i+t+offset i = u+t := by abel
    rw [he] at h₁
    rw [sub_add_cancel] at h₂
    exact h₁.symm.trans ((hB _).trans h₂)
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp h
  have h₀ : u ∈ outgoing B W d := by simp [hu]
  have hout : u+t ∈ outgoing B W d := by
    simp only [outgoing, Finset.mem_sdiff, mem_neighbours] at h₀ ⊢
    refine ⟨(hB u).mpr h₀.1,?_⟩
    rw [add_right_comm, hW]
    exact h₀.2
  rw [hu, Finset.mem_singleton] at hout
  have ht : t = 0 := (add_eq_left.mp hout)
  exact hij ((offset_injective hx hy (sub_eq_zero.mp ht)).symm)

/-- A cut meeting at most three edges and balanced between the two parts
has empty boundary. -/
private theorem balanced_cut (hx : 2 ≤ x) (hy : 2 ≤ y)
    (B W : Finset (Cell x y)) (he : B.card = W.card) (h : boundarySize B W ≤ 3) :
    ∀ d u, u ∈ B ↔ u + offset d ∈ W := by
  have heq (d) : (incoming B W d).card = (outgoing B W d).card := by
    have := balance B W d
    omega
  have hh := h
  simp only [boundarySize, Fin.sum_univ_three, heq] at hh
  have perfect (d) (hs : (outgoing B W d).card = 0) :=
    same_of_empty B W d hs ((heq d).trans hs)
  by_cases h₀ : (outgoing B W 0).card = 0
  · by_cases h₁ : (outgoing B W 1).card = 0
    · have h₂ : (outgoing B W 2).card = 0 := by
        by_contra hn
        exact no_single_crossing hx hy B W (i := 0) (j := 1) (d := 2) (by decide)
          (perfect 0 h₀) (perfect 1 h₁) (by omega)
      intro d
      fin_cases d
      · exact perfect 0 h₀
      · exact perfect 1 h₁
      · exact perfect 2 h₂
    · exfalso
      exact no_single_crossing hx hy B W (i := 0) (j := 2) (d := 1) (by decide)
        (perfect 0 h₀) (perfect 2 (by omega)) (by omega)
  · exfalso
    exact no_single_crossing hx hy B W (i := 1) (j := 2) (d := 0) (by decide)
      (perfect 1 (by omega)) (perfect 2 (by omega)) (by omega)

variable [NeZero x] [NeZero y]

private theorem white_heavier (hx : 2 ≤ x) (hy : 2 ≤ y)
    (B W : Finset (Cell x y)) (he : B.card < W.card) (h : boundarySize B W ≤ 3) :
    B.card + W.card = 1 ∨ Bᶜ.card + Wᶜ.card = 1 := by
  have b₀ := balance B W 0
  have b₁ := balance B W 1
  have b₂ := balance B W 2
  simp only [boundarySize, Fin.sum_univ_three] at h
  have hw : W.card = B.card + 1 := by omega
  have hs (d : Fin 3) : B ⊆ neighbours W d := by
    apply Finset.sdiff_eq_empty_iff_subset.mp
    apply Finset.card_eq_zero.mp
    change (outgoing B W d).card = 0
    fin_cases d
    · change (outgoing B W 0).card = 0; omega
    · change (outgoing B W 1).card = 0; omega
    · change (outgoing B W 2).card = 0; omega
  have hin : B ⊆ interior W := by
    intro u hu
    have m (d) := (mem_neighbours W d u).mp (hs d hu)
    have m₀ := m 0
    have m₁ := m 1
    have m₂ := m 2
    simpa [KoszulIncidence.interior,offset, Matrix.cons_val, Prod.add_def,left,down,sub_eq_add_neg] using
      (show u + offset 0 ∈ W ∧ u + offset 1 ∈ W ∧ u + offset 2 ∈ W from ⟨m₀,m₁,m₂⟩)
  by_cases hp : W = Finset.univ
  · right
    simp only [Finset.card_compl, hp, Finset.card_univ] at hw ⊢
    omega
  · have hn : W.Nonempty := Finset.card_pos.mp (by omega)
    have hlo := support_deficit_pos W hn hp
    have hhi := Finset.card_le_card hin
    obtain ⟨u,hu⟩ := support_deficit_one hx hy W hp (by omega)
    have h1 : W.card = 1 := by simp [hu]
    left
    omega

theorem boundarySize_compl (B W : Finset (Cell x y)) : boundarySize Bᶜ Wᶜ = boundarySize B W := by
  have ho (d) : outgoing Bᶜ Wᶜ d = incoming B W d := by
    ext u
    simp [outgoing,incoming,and_comm]
  have hi (d) : incoming Bᶜ Wᶜ d = outgoing B W d := by
    ext u
    simp [outgoing,incoming,and_comm]
  simp [boundarySize,ho,hi,add_comm]

/-- The edge cuts of size at most three on the periodic honeycomb
are the trivial cuts and the stars of individual vertices. -/
theorem classify_three_cut (hx : 2 ≤ x) (hy : 2 ≤ y)
    (B W : Finset (Cell x y)) (h : boundarySize B W ≤ 3) :
    B.card + W.card ≤ 1 ∨ Bᶜ.card + Wᶜ.card ≤ 1 := by
  rcases lt_trichotomy B.card W.card with hl | he | hg
  · exact (white_heavier hx hy B W hl h).imp (fun h => h.le) (fun h => h.le)
  · have same := balanced_cut hx hy B W he h
    have hBW (u) : u ∈ B ↔ u ∈ W := by simpa [offset,Matrix.cons_val] using same 0 u
    have eqBW : B = W := Finset.ext hBW
    by_cases hw : W.Nonempty
    · obtain ⟨u,hu⟩ := hw
      have closed (v) (hv : v ∈ W) : left v ∈ W ∧ down v ∈ W := by
        have hvB := (hBW v).mpr hv
        simpa [offset,Matrix.cons_val,Prod.add_def,sub_eq_add_neg,left,down] using
          And.intro ((same 1 v).mp hvB) ((same 2 v).mp hvB)
      have allW := Finset.eq_univ_of_forall (full_of_predecessors (fun v => v ∈ W) closed hu)
      simp [eqBW,allW]
    · simp [eqBW,Finset.not_nonempty_iff_eq_empty.mp hw]
  · have he' : Bᶜ.card < Wᶜ.card := by
      have := Finset.card_le_univ W
      have := Finset.card_le_univ B
      simp only [Finset.card_compl]
      omega
    have h' := white_heavier hx hy Bᶜ Wᶜ he' (by simpa [boundarySize_compl] using h)
    rcases h' with h₀ | h₁
    · exact Or.inr h₀.le
    · exact Or.inl (by simpa using h₁.le)

end Baxter.XYZ.Cech
