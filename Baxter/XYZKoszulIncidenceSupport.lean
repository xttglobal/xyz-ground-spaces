/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKoszulIncidenceGeometry

namespace Baxter.XYZ.KoszulIncidence

variable {x y : ℕ}

/-- Black cells whose three incident whites all belong to the support. -/
def interior (D : Finset (Cell x y)) : Finset (Cell x y) :=
  D.filter (fun u => left u ∈ D ∧ down u ∈ D)

private theorem interior_subset (D : Finset (Cell x y)) : interior D ⊆ D :=
  Finset.filter_subset _ _

variable [NeZero x] [NeZero y]

theorem support_deficit_pos (D : Finset (Cell x y)) (hn : D.Nonempty) (hp : D ≠ Finset.univ) :
    0 < D.card - (interior D).card := by
  have hs := interior_subset D
  by_contra! hz
  have hcard := Finset.card_le_card hs
  have he : interior D = D := Finset.eq_of_subset_of_card_le hs (by omega)
  have closed (u) (hu : u ∈ D) : left u ∈ D ∧ down u ∈ D := by
    have : u ∈ interior D := he.symm ▸ hu
    exact (Finset.mem_filter.mp this).2
  obtain ⟨a,ha⟩ := hn
  exact hp (Finset.eq_univ_of_forall (full_of_predecessors (fun u => u ∈ D) closed ha))

/-- A proper support with exactly one missing full incidence triple is a
singleton, including when either torus period equals two. -/
theorem support_deficit_one (hx : 2 ≤ x) (hy : 2 ≤ y) (D : Finset (Cell x y))
    (hp : D ≠ Finset.univ) (hdef : D.card - (interior D).card = 1) :
    ∃ d, D = {d} := by
  have hs : (D \ interior D).card = 1 := (Finset.card_sdiff_of_subset (interior_subset D)).trans hdef
  obtain ⟨d,hd⟩ := Finset.card_eq_one.mp hs
  have hdD : d ∈ D := (Finset.mem_sdiff.mp (show d ∈ D \ interior D by simp [hd])).1
  have closed (u) (hu : u ≠ d) (hD : u ∈ D) : left u ∈ D ∧ down u ∈ D := by
    have hi : u ∈ interior D := by
      by_contra hn
      have hm := Finset.mem_sdiff.mpr ⟨hD,hn⟩
      rw [hd] at hm
      exact hu (Finset.mem_singleton.mp hm)
    exact (Finset.mem_filter.mp hi).2
  refine ⟨d,Finset.eq_singleton_iff_unique_mem.mpr ⟨hdD,?_⟩⟩
  intro a ha
  by_contra had
  apply hp
  apply Finset.eq_univ_of_forall
  intro b
  by_cases hb : b = d
  · exact hb ▸ hdD
  · exact full_off_one hx hy d (fun u => u ∈ D) closed had ha hb

end Baxter.XYZ.KoszulIncidence
