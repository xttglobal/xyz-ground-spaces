/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZMatchingGeometry

noncomputable section
open scoped Classical
namespace Baxter.XYZ

/-- Each component of a honeycomb matching complement contains at least two
black vertices. Counting the black vertices over components bounds the cycle count. -/
theorem honeycomb_cycle_bound (x y : ℕ) [NeZero x] [NeZero y] (hx : 2 ≤ x) (hy : 2 ≤ y)
    (M : Matching x y) : 2 * cycleCount M ≤ x*y := by
  classical
  letI : Fact (1 < x) := ⟨hx⟩
  letI : Fact (1 < y) := ⟨hy⟩
  let G := complementGraph M
  letI := Fintype.ofFinite G.ConnectedComponent
  let rel (C : G.ConnectedComponent) (u : Cell x y) := G.connectedComponentMk (u,false) = C
  have white_in (C : G.ConnectedComponent) : ∃ w : Cell x y, G.connectedComponentMk (w,true) = C := by
    induction C using SimpleGraph.ConnectedComponent.ind with
    | _ v =>
      rcases v with ⟨u,s⟩
      cases s
      · have hn := Honeycomb.residual_left_degree M u
        obtain ⟨w,hw⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (Honeycomb.residual M u)).card)
        exact ⟨w,(SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
          (Honeycomb.residual_adj M (Finset.mem_filter.mp hw).2)).symm⟩
      · exact ⟨u,rfl⟩
  have hlow (C : G.ConnectedComponent) (_ : C ∈ Finset.univ) :
      2 ≤ (Finset.univ.bipartiteAbove rel C).card := by
    obtain ⟨w,hw⟩ := white_in C
    rw [← Honeycomb.residual_right_degree M w]
    apply Finset.card_le_card
    intro u hu
    exact (Finset.mem_bipartiteAbove rel).mpr ⟨Finset.mem_univ _, (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      (Honeycomb.residual_adj M (Finset.mem_filter.mp hu).2)).trans hw⟩
  have hhigh (u : Cell x y) (_ : u ∈ Finset.univ) : (Finset.univ.bipartiteBelow rel u).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact ((Finset.mem_bipartiteBelow rel).mp ha).2.symm.trans ((Finset.mem_bipartiteBelow rel).mp hb).2
  have h := Finset.card_mul_le_card_mul rel hlow hhigh
  simpa [cycleCount, ← Nat.card_eq_fintype_card, G, Nat.card_prod, ZMod.card, Nat.mul_comm] using h

end Baxter.XYZ
