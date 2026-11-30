/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechPhysicalColumns
import Baxter.XYZCechTopComparison
import Baxter.XYZCechSubsetRemoval

noncomputable section
namespace Baxter.XYZ.Cech

variable {x y n k : ℕ} [NeZero x] [NeZero y]
variable (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool) (z : ℂ)

omit [NeZero x] [NeZero y] in
/-- Sampling at a fixed affine-overlap cell erases the dependent twists.
This records the signed row of a single exterior basis source. -/
theorem sample_single_remove (s T : Finset (Fin k)) (j : Fin k) (hj : j ∉ s)
    (he : insert j s = T) (b : (laurentColumn (spinTwist e index T)).space)
    (cell : List (Option Bool)) :
    sample _ cell ((physicalSubsetRows e index z).boundary (Pi.single T b) s) =
      insertionSign s j • equation z (numberedFace e (index j).1) (index j).2
        (sample _ cell b) := by
  subst T
  rw [SubsetRows.boundary_single_remove _ s j hj,map_smul]
  exact congrArg (insertionSign s j • ·) (sample_rowBetween e z _ _ _ _ (spinTwist_insert e index s j hj) b cell)

theorem sign_inv (s : Finset (Fin k)) (a : Fin k) : insertionSign s a ≠ 0 := by
  simp [insertionSign]

/-- At a harmonic target a double supplies a cubical cycle supported
in one exterior summand. Its two contractions distinguish the desired parity
at the selected site, and all its other harmonic targets vanish. -/
theorem uniform_single_source (hx : 2 ≤ x) (hy : 2 ≤ y) (S : Finset (Fin k))
    (hS : uniformSubset index S) (hpos : S.card ≠ 0)
    (v : laurentCycles (spinTwist e index S) n) :
    ∃ (T : Finset (Fin k)) (b : laurentCycles (spinTwist e index T) n),
      T.card = S.card+1 ∧ ∀ U : Finset (Fin k), uniformSubset index U →
        topSample _ ((physicalSubsetRows e index z).boundary (Pi.single T b.val) U) =
          topSample _ ((Pi.single S v.val : (physicalSubsetRows e index z).family) U) := by
  classical
  let K := physicalSubsetRows e index z
  obtain ⟨hhigh,u,p,hp,hn⟩ := uniform_top e index S hS hpos
  let a := index.symm (u,!p)
  let T := insert a S
  have ha : a ∉ S := hn
  have hv : (index a).1 = u := by simp [a]
  have hwidth := spinTwist_insert e index S a ha
  let t (l : Bool) : Top (spinTwist e index S) :=
    if l = (index a).2 then (insertionSign S a)⁻¹ • topSample _ v.val else 0
  obtain ⟨b,hb⟩ := high_pair_preimage e (index a).1 z (spinTwist e index T) (spinTwist e index S)
    hwidth hhigh t
  let cell := List.replicate n (none : Option Bool)
  have hh (l) : (Submodule.Quotient.mk (equation z (numberedFace e (index a).1) l
        (sample (spinTwist e index T) cell b.val)) : Top (spinTwist e index S)) = t l := by
    have H := hb l
    change Submodule.Quotient.mk (sample _ cell _) = _ at H
    rw [sample_rowBetween] at H
    exact H
  refine ⟨T,b,Finset.card_insert_of_notMem ha,?_⟩
  intro U hU
  by_cases hn' : ∃ j ∉ U, insert j U = T
  · obtain ⟨j,hj,he⟩ := hn'
    have same := same_face_of_uniform_removals index hx hy S U a j ha hj he.symm hS hU
    have hwU := spinTwist_insert e index U j hj
    have hTw : spinTwist e index U = spinTwist e index S := by
      rw [hwU,hwidth,he,same]
    by_cases hj' : j=a
    · subst j
      have hUS : U=S := by
        have H := congrArg (Finset.erase · a) he
        simpa [T,Finset.erase_insert hj,Finset.erase_insert ha] using H
      subst U
      simp only [Pi.single_eq_same]
      change Submodule.Quotient.mk (sample _ cell _) = _
      rw [sample_single_remove e index z S T a ha he]
      change (LinearMap.range (lastBoundary (spinTwist e index S))).mkQ (_ • _) = _
      rw [map_smul,Submodule.mkQ_apply,hh]
      simp [t,smul_smul,sign_inv]
    · have hUS : U ≠ S := by
        rintro rfl
        have hm : j ∈ T := he ▸ Finset.mem_insert_self j U
        change j ∈ insert a U at hm
        simp [hj,hj'] at hm
      have hpar : (index j).2 ≠ (index a).2 :=
        fun h => hj' (index.injective (Prod.ext same.symm h))
      rw [Pi.single_eq_of_ne hUS,map_zero]
      change Submodule.Quotient.mk (sample _ cell _) = 0
      rw [sample_single_remove e index z U T j hj he]
      change insertionSign U j • Submodule.Quotient.mk _ = (0 : Top (spinTwist e index U))
      rw [hTw,← same]
      rw [hh]
      simp [t,hpar]
  · push Not at hn'
    rw [SubsetRows.boundary_single_other K U T b.val hn',map_zero]
    have hUS : U ≠ S := fun h => hn' a (h ▸ ha) (h ▸ rfl)
    simp [Pi.single_eq_of_ne hUS]

end Baxter.XYZ.Cech
