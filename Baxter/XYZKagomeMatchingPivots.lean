/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeMatchingChartRows
import Baxter.XYZKagomeRegularKoszul

/-! Choice of one ambient spin coordinate per residual cycle.
The remaining sites give triangular linear equations. -/
noncomputable section
open scoped Classical
namespace Baxter.XYZ.Collision
open MvPolynomial Honeycomb LocalKoszul

variable {x y : ℕ} [NeZero x] [NeZero y] [Fact (1<x)] [Fact (1<y)]

def isCyclePivot (M : Matching x y) (j : Edge x y) : Prop := cycleEdge M (spinCycle M j)=j

theorem isCyclePivot_cycleEdge (M : Matching x y) (a : MatchingCycle M) : isCyclePivot M (cycleEdge M a) := by
  rw [isCyclePivot,(cycleEdge_spec M a).2]

theorem pivot_bit (M : Matching x y) (j : Edge x y) (hp : isCyclePivot M j) : chartBit M j=1 := by
  exact hp ▸ (cycleEdge_spec M (spinCycle M j)).1

theorem pivot_not_matching (M : Matching x y) {j : Edge x y} (hp : isCyclePivot M j) : j∉M.val := by
  intro hm
  have h := (zero_iff (reference M) j).mpr hm
  change chartBit M j=0 at h
  rw [pivot_bit M j hp] at h
  contradiction

def pivotEquation (z : ℂ) (M : Matching x y) (e j : Edge x y) : ChartRing x y :=
  if isCyclePivot M j then matchingCycleRow z M e (spinCycle M j) else matchingSiteRow z M e j

def linearPivots (M : Matching x y) (e : Edge x y) : Finset (Edge x y) :=
  Finset.univ.filter (fun j => j≠e ∧ ¬isCyclePivot M j)

def quadraticPivots (M : Matching x y) : Finset (Edge x y) := Finset.univ.filter (isCyclePivot M)

def orderedPivots (M : Matching x y) (e : Edge x y) : List (Edge x y) :=
  (linearPivots M e).toList++(quadraticPivots M).toList

theorem pivot_generated_span {R : Type*} [CommRing R] (l : List R) :
    LocalKoszul.generated l=Ideal.span {r | r∈l} := by
  induction l with
  | nil => simp [generated]
  | cons r l ih =>
    have eq : {a | a∈r::l}=insert r {a | a∈l} := by ext a; simp
    rw [generated,ih,eq,Ideal.span_insert,sup_comm]

theorem generated_pivots (z : ℂ) (M : Matching x y) (e : Edge x y) (he : e∈M.val) :
    generated ((orderedPivots M e).map (pivotEquation z M e))=matchingChartIdeal z M e := by
  rw [pivot_generated_span,matchingChartIdeal]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro a ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    unfold pivotEquation
    split_ifs
    · exact Ideal.subset_span (Or.inr (Set.mem_range_self _))
    · exact Ideal.subset_span (Or.inl (Set.mem_range_self _))
  · apply Ideal.span_le.mpr
    rintro _ (⟨j,rfl⟩|⟨C,rfl⟩)
    · by_cases je : j=e
      · subst j
        have z₀ := (zero_iff (reference M) e).mpr he
        simp [matchingSiteRow,chartBit,z₀]
      by_cases hp : isCyclePivot M j
      · simp [matchingSiteRow,pivot_bit M j hp,show cycleEdge M (spinCycle M j)=j from hp]
      · apply Ideal.subset_span
        exact List.mem_map.mpr ⟨j,by simp [orderedPivots,linearPivots,je,hp],if_neg hp⟩
    · apply Ideal.subset_span
      refine List.mem_map.mpr ⟨cycleEdge M C,?_,?_⟩
      · simp [orderedPivots,quadraticPivots,isCyclePivot_cycleEdge]
      · rw [pivotEquation,if_pos (isCyclePivot_cycleEdge M C),(cycleEdge_spec M C).2]

end Baxter.XYZ.Collision
