/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomePivotExpansion
import Baxter.XYZKagomeMatchingChartIdeal

/-! The localized physical graph equations form a regular sequence in
the original ambient polynomial spin chart, including at double points. -/
noncomputable section
namespace Baxter.XYZ.Collision
open MvPolynomial Honeycomb LocalKoszul

variable {R S : Type*} [CommRing R] [CommRing S]

theorem pivot_generated_map (φ : R →+* S) (l : List R) :
    (generated l).map φ=generated (l.map φ) := by
  induction l with
  | nil => simp [generated]
  | cons r l ih => simp [generated,Ideal.map_sup,Ideal.map_span,ih]

variable {x y : ℕ} [NeZero x] [NeZero y] [Fact (1<x)] [Fact (1<y)]
variable (z : ℂ) (M : Matching x y) (e : Edge x y)

private theorem regular_pivot_step (T : Submonoid (ChartRing x y)) [Algebra (ChartRing x y) S] [IsLocalization T S]
    (den : matchingDenom z e∈T) (j : Edge x y) (ej : e≠j) (tail : List (Edge x y)) (nj : j∉tail)
    (order : ∀ l∈tail,¬isCyclePivot M j ∨ isCyclePivot M l) (v : S) :
    let q := pivotEquation z M e
    let φ := algebraMap (ChartRing x y) S
    φ (q j)*v∈generated (tail.map (φ ∘ q)) → v∈generated (tail.map (φ ∘ q)) := by
  dsimp only
  let E := expandSite j
  let q := pivotEquation z M e
  let J := generated (tail.map q)
  let c (i : Edge x y) := (E (q i)).coeff 0
  let I := generated (tail.map c)
  have hJ : J.map E.toRingEquiv.toRingHom=I.map Polynomial.C := by
    simp only [I,J,pivot_generated_map,List.map_map]
    apply congrArg generated
    apply List.map_congr_left
    intro l hl
    obtain ⟨a,ha⟩ := pivot_previous_constant z M e j l ej (fun h => nj (h ▸ hl)) (order l hl)
    change E (q l)=Polynomial.C (c l)
    change E (q l)=Polynomial.C a at ha
    simp [c,ha]
  obtain ⟨m,deg,ha⟩ := pivot_profile z M e j ej
  have inv : E.symm (Polynomial.C ((E (q j)).coeff m))∈T := ha.elim (fun a => a ▸ T.one_mem) (fun a => a ▸ den)
  have mapped : J.map (algebraMap (ChartRing x y) S)=generated (tail.map ((algebraMap (ChartRing x y) S) ∘ q)) := by
    rw [show J=generated (tail.map q) from rfl,pivot_generated_map,List.map_map]
  simpa only [mapped] using localized_pivot_regular T E.toRingEquiv J I hJ (q j) m deg inv v

/-- After inverting the denominator, quadrics in distinct cycle
coordinates and the triangular site equations give a regular sequence. -/
theorem matching_pivots_regular (he : e∈M.val) (T : Submonoid (ChartRing x y))
    [Algebra (ChartRing x y) S] [IsLocalization T S] (den : matchingDenom z e∈T) :
    Regular ((orderedPivots M e).map ((algebraMap (ChartRing x y) S) ∘ pivotEquation z M e)) := by
  classical
  let φ := (algebraMap (ChartRing x y) S) ∘ pivotEquation z M e
  have quad (Q : List (Edge x y)) (nodup : Q.Nodup) (hq : ∀ j∈Q,isCyclePivot M j) : Regular (Q.map φ) := by
    induction Q with
    | nil => trivial
    | cons j Q ih =>
      have hp := hq j List.mem_cons_self
      have ej : e≠j := fun h => pivot_not_matching M hp (h ▸ he)
      exact ⟨ih nodup.tail (fun l hl => hq l (List.mem_cons_of_mem _ hl)),fun v =>
        regular_pivot_step z M e T den j ej Q (List.nodup_cons.mp nodup).1
          (fun l h => Or.inr (hq l (List.mem_cons_of_mem _ h))) v⟩
  let Q := (quadraticPivots M).toList
  have hq (j) (hj : j∈Q) : isCyclePivot M j := (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
  have lin (L : List (Edge x y)) (nodup : L.Nodup) (hl : ∀ j∈L,j≠e ∧ ¬isCyclePivot M j) :
      Regular ((L++Q).map φ) := by
    induction L with
    | nil => exact quad Q (Finset.nodup_toList _) hq
    | cons j L ih =>
      have ne := hl j List.mem_cons_self
      have nj : j∉L++Q := by
        intro hn
        exact (List.mem_append.mp hn).elim (List.nodup_cons.mp nodup).1 (fun h => ne.2 (hq _ h))
      exact ⟨ih nodup.tail (fun l h => hl l (List.mem_cons_of_mem _ h)),fun v =>
        regular_pivot_step z M e T den j ne.1.symm (L++Q) nj (fun _ _ => Or.inl ne.2) v⟩
  exact lin (linearPivots M e).toList (Finset.nodup_toList _) (fun j hj => (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2)

end Baxter.XYZ.Collision
