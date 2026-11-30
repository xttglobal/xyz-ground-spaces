/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeNormalizationSections
import Baxter.XYZKagomeNormalizationBranches
import Baxter.XYZKagomeNormalizationRing

noncomputable section
open scoped Classical
namespace Baxter.XYZ.Collision
open Honeycomb

variable {x y : ℕ} [NeZero x] [NeZero y] [Fact (1 < x)] [Fact (1 < y)]
variable {z : ℂ} {a : Fin 4 → ℂ} (A : ∀ i, Arc z (a i))

/-- Restrict a physical edge slope to each marked normalization branch. -/
def spinGerm (M : Matching x y) (k : Fin 4) (e : Edge x y) (b : Mask (cycleCount M-1)) : Disc :=
  let p := (branchEquiv M b).val
  markedCoords A (p.2,k) (p.1.val.val e)

def cycleParameter (M : Matching x y) (c : (complementGraph M).ConnectedComponent)
    (b : Mask (cycleCount M-1)) : Disc :=
  if cycleBit M b c then -PowerSeries.X else PowerSeries.X

private theorem toggleNext : ∀ (P : Equiv.Perm (Fin 3)) (d : Fin 3), d ≠ 0 →
    (P (Equiv.swap 1 2 d) = P 0+1 ↔ P d ≠ P 0+1) := by decide

private theorem switched_slope (P : Equiv.Perm (Fin 3)) (b : Bool) (d : Fin 3) (u t : Disc) :
    (if P ((if b then Equiv.swap 1 2 else Equiv.refl _) d) = P 0 then t
      else if P ((if b then Equiv.swap 1 2 else Equiv.refl _) d) = P 0+1
        then u+PowerSeries.X else u-PowerSeries.X) =
      if d=0 then t else u+(if P d=P 0+1 then (if b then -PowerSeries.X else PowerSeries.X)
        else -(if b then -PowerSeries.X else PowerSeries.X)) := by
  by_cases h : d=0
  · subst d
    have hs : Equiv.swap (1:Fin 3) 2 0 = 0 := by decide
    cases b <;> simp [hs]
  · have hs : Equiv.swap (1:Fin 3) 2 d ≠ 0 := by
      fin_cases d <;> first | contradiction | decide
    have ht := toggleNext P d h
    cases b <;> by_cases hn : P d=P 0+1 <;> simp [h,hs,ht,hn,sub_eq_add_neg]

theorem spinGerm_eq (M : Matching x y) (k : Fin 4) (e : Edge x y) (b : Mask (cycleCount M-1)) :
    spinGerm A M k e b = if (reference M).val.val e = 0 then (A k).singleton else
      (A k).center + (if (originPerm M).symm ((reference M).val.val e) = (originPerm M).symm 0+1 then
        cycleParameter M ((complementGraph M).connectedComponentMk (e.1,false)) b
        else -(cycleParameter M ((complementGraph M).connectedComponentMk (e.1,false)) b)) := by
  simp only [spinGerm,markedCoords,branch_colour,branch_singleton,cycleParameter]
  exact switched_slope _ _ _ _ _

omit [Fact (1 < x)] [Fact (1 < y)] in
theorem parameter_eq (M : Matching x y) {c : (complementGraph M).ConnectedComponent}
    (h : c ≠ anchor M) : cycleParameter M c = coordinate (cycleIndex M ⟨c,h⟩) := by
  funext b
  cases he : b (cycleIndex M ⟨c,h⟩) <;> simp [cycleParameter,cycleBit,h,coordinate,he]

omit [Fact (1 < x)] [Fact (1 < y)] in
private theorem parameter_mem (M : Matching x y) (c : (complementGraph M).ConnectedComponent) :
    cycleParameter M c ∈ localRing (cycleCount M-1) := by
  by_cases h : c=anchor M
  · subst c
    change (fun b => if cycleBit M b (anchor M) then -PowerSeries.X else PowerSeries.X) ∈ _
    simp only [cycleBit]
    exact (localRing (cycleCount M-1)).algebraMap_mem PowerSeries.X
  · rw [parameter_eq M h]
    exact Algebra.subset_adjoin ⟨_,rfl⟩

theorem spinGerm_fun (M : Matching x y) (k : Fin 4) (e : Edge x y) :
    spinGerm A M k e = if (reference M).val.val e = 0 then algebraMap Disc _ (A k).singleton else
      algebraMap Disc _ (A k).center +
      (if (originPerm M).symm ((reference M).val.val e) = (originPerm M).symm 0+1 then
        cycleParameter M ((complementGraph M).connectedComponentMk (e.1,false))
        else -(cycleParameter M ((complementGraph M).connectedComponentMk (e.1,false)))) := by
  funext b
  rw [spinGerm_eq]
  split_ifs <;> rfl

theorem spinGerm_mem (M : Matching x y) (k : Fin 4) (e : Edge x y) :
    spinGerm A M k e ∈ localRing (cycleCount M-1) := by
  rw [spinGerm_fun]
  split_ifs
  · exact (localRing _).algebraMap_mem _
  · exact (localRing _).add_mem ((localRing _).algebraMap_mem _) (parameter_mem _ _)
  · exact (localRing _).add_mem ((localRing _).algebraMap_mem _) ((localRing _).neg_mem (parameter_mem _ _))

private theorem edge_in (M : Matching x y) (c : (complementGraph M).ConnectedComponent) :
    ∃ e : Edge x y, e ∉ M.val ∧ (complementGraph M).connectedComponentMk (e.1,false) = c := by
  induction c using SimpleGraph.ConnectedComponent.ind with
  | _ v =>
    obtain ⟨u,s⟩ := v
    cases s
    · have h := residual_left_degree M u
      obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (residual M u)).card)
      obtain ⟨j,hj,_⟩ := (Finset.mem_filter.mp hv).2
      exact ⟨(u,j),hj,rfl⟩
    · have h := residual_right_degree M u
      obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun v => residual M v u)).card)
      have he := (Finset.mem_filter.mp hv).2
      have heq := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (residual_adj M he)
      obtain ⟨j,hj,_⟩ := he
      exact ⟨(v,j),hj,heq⟩

/-- The spin slopes on the tori generate exactly the local ring of
signed cycle coordinates over the common formal parameter. -/
theorem actual_spin_ring (M : Matching x y) (k : Fin 4) :
    Algebra.adjoin Disc (Set.range (spinGerm A M k)) = localRing (cycleCount M-1) := by
  let S := Algebra.adjoin Disc (Set.range (spinGerm A M k))
  apply le_antisymm
  · exact Algebra.adjoin_le fun _ ⟨e,he⟩ => he ▸ spinGerm_mem A M k e
  · apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    let c := (cycleIndex M).symm i
    obtain ⟨e,he,hec⟩ := edge_in M c.val
    have hz := (zero_iff (reference M) e).not.mpr he
    have hm : spinGerm A M k e ∈ S := Algebra.subset_adjoin ⟨e,rfl⟩
    rw [spinGerm_fun, if_neg hz, hec, parameter_eq M c.property] at hm
    have hi : cycleIndex M c = i := Equiv.apply_symm_apply _ _
    rw [hi] at hm
    have sub := S.sub_mem hm (S.algebraMap_mem (A k).center)
    split_ifs at sub
    · simpa using sub
    · simpa using S.neg_mem sub

end Baxter.XYZ.Collision
