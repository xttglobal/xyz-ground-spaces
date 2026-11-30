/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechCriticalPair
import Baxter.XYZCechTopPivots

noncomputable section
namespace Baxter.XYZ.Cech

variable {n k x y : ℕ}
variable (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool) (z : ℂ)

/-- The one-double ordinary cochains concentrated at a specified doubled
vertex and on the two pivot words of that vertex. -/
def fixedDouble (d : Cell x y × Bool) : Submodule ℂ (topExterior e index z).family := by
  classical
  exact Submodule.pi Set.univ fun S => if doubleAt index S d then
    topPivots (numberedFace e d) (spinTwist e index S) else ⊥

theorem mem_fixedDouble (d : Cell x y × Bool) (v : (topExterior e index z).family) :
    v ∈ fixedDouble e index z d ↔ ∀ S,
      v S ∈ topPivots (numberedFace e d) (spinTwist e index S) ∧ (¬doubleAt index S d → v S=0) := by
  classical
  change (∀ S ∈ Set.univ, v S ∈ (if doubleAt index S d then topPivots (numberedFace e d) (spinTwist e index S) else ⊥)) ↔ _
  simp only [Set.mem_univ,forall_true_left]
  apply forall_congr'
  intro S
  by_cases h : doubleAt index S d
  · rw [if_pos h]
    exact ⟨fun H => ⟨H,fun h₀ => (h₀ h).elim⟩,And.left⟩
  · rw [if_neg h]
    change v S = 0 ↔ _
    exact ⟨fun he => ⟨he ▸ Submodule.zero_mem _,fun _ => he⟩,fun H => H.2 h⟩

private theorem common_target (S U : Finset (Fin k)) (a j : Fin k) (ha : a∉S) (hj : j∉U)
    (he : insert j U = insert a S) (hf : (index j).1 = (index a).1)
    (v : Top (spinTwist e index S)) (b : Top (spinTwist e index (insert a S)))
    (hb : ∀ l, topRowBetween e z (index a).1 l _ _ (spinTwist_insert e index S a ha) b =
      if l=(index a).2 then (insertionSign S a)⁻¹ • v else 0) :
    (topExterior e index z).boundary (Pi.single (insert a S) b) U =
      (Pi.single S v : (topExterior e index z).family) U := by
  classical
  by_cases hja : j=a
  · subst j
    have hu : U=S := by
      simpa [Finset.erase_insert hj,Finset.erase_insert ha] using congrArg (fun V : Finset (Fin k) => V.erase a) he
    subst U
    rw [SubsetRows.boundary_single_remove _ S a ha,Pi.single_eq_same]
    change insertionSign S a • topRowBetween e z (index a).1 (index a).2 _ _ (spinTwist_insert e index S a ha) b = v
    rw [hb,if_pos rfl]
    simp [smul_smul,sign_inv]
  · have hu : U≠S := by
      rintro rfl
      have hm : j∈insert a U := he ▸ Finset.mem_insert_self j U
      simp [hj,hja] at hm
    have hp : (index j).2 ≠ (index a).2 := fun h => hja (index.injective (Prod.ext hf h))
    rw [Pi.single_eq_of_ne hu]
    obtain ⟨r,rfl⟩ := Submodule.Quotient.mk_surjective _ b
    have ht : spinTwist e index U = spinTwist e index S := by
      rw [spinTwist_insert e index U j hj,spinTwist_insert e index S a ha,he,hf]
    have hb' := hb (index j).2
    rw [if_neg hp,topRowBetween_mk] at hb'
    rw [←he,SubsetRows.boundary_single_remove _ U j hj]
    change insertionSign U j • topRowBetween e z (index j).1 (index j).2 _ _ (spinTwist_insert e index U j hj) (Submodule.Quotient.mk r) = 0
    rw [topRowBetween_mk,hf,ht,hb',smul_zero]

variable [NeZero x] [NeZero y]

/-- Transfer a single one-double class, modulo a signed physical boundary,
to pivot-supported terms at any different vertex of its single sublattice. -/
theorem move_double (hx : 2 ≤ x) (hy : 2 ≤ y) (S : Finset (Fin k)) (hc : S.card=n+1)
    (d g : Cell x y × Bool) (hd : doubleAt index S d) (hs : g.2=d.2) (hne : g≠d)
    (v : Top (spinTwist e index S)) :
    (Pi.single S v : (topExterior e index z).family) ∈
      LinearMap.range (topExterior e index z).boundary ⊔ fixedDouble e index z g := by
  classical
  let K := topExterior e index z
  have hone : vertexOccupation index S g = 1 := Fin.ext (by simpa [doubleProfile,hs,hne] using hd g)
  obtain ⟨b,_,habs⟩ := occupation_one index S g hone
  let a := index.symm (g,!b)
  have ha : a∉S := habs
  have hface : (index a).1 = g := by simp [a]
  let T := insert a S
  let w := spinTwist_insert e index S a ha
  let target (l : Bool) : Top (spinTwist e index S) :=
    if l=(index a).2 then (insertionSign S a)⁻¹ • v else 0
  obtain ⟨c,hp,hc'⟩ := top_pair_preimage e (index a).1 z (regularSpins e d)
    (by rw [hface]; exact disjoint_regular e d g hs hne)
    (spinTwist e index T) (spinTwist e index S) w (double_twist e index S d hd) target
  let r : K.family := Pi.single S v - K.boundary (Pi.single T c)
  refine Submodule.mem_sup.mpr ⟨K.boundary (Pi.single T c),⟨_,rfl⟩,r,?_,by simp [r]⟩
  apply (mem_fixedDouble e index z g r).mpr
  intro U
  have zero_suff (hz : r U=0) : r U ∈ topPivots (numberedFace e g) (spinTwist e index U) ∧
      (¬doubleAt index U g → r U=0) := ⟨hz ▸ Submodule.zero_mem _,fun _ => hz⟩
  by_cases H : ∃ j ∉ U, insert j U = T
  · obtain ⟨j,hj,he⟩ := H
    have cu : U.card=n+1 := by
      have := congrArg Finset.card he
      simpa [T,Finset.card_insert_of_notMem ha,Finset.card_insert_of_notMem hj,hc] using this
    by_cases hdU : doubledSubset index U
    · obtain ⟨g',hg'⟩ := (doubled_profile_iff index U).mp hdU
      rcases double_removals index hx hy S U a j ha hj he.symm d g' hd hg'
          (hface ▸ hs) (hface ▸ hne) with ⟨_,hja⟩ | ⟨heq,hjd⟩
      · apply zero_suff
        apply sub_eq_zero.mpr
        exact (common_target e index z S U a j ha hj he hja v c hc').symm
      · have g'g : g'=g := heq.trans hface
        have hg : doubleAt index U g := g'g ▸ hg'
        have hu : U≠S := by
          rintro rfl
          have ja : j=a := by
            have hm : j∈T := he ▸ Finset.mem_insert_self j U
            change j∈insert a U at hm
            simpa [hj] using hm
          exact hne (hface.symm.trans (ja ▸ hjd))
        refine ⟨?_,fun hn => False.elim (hn hg)⟩
        change (Pi.single S v : K.family) U - K.boundary (Pi.single T c) U ∈ _
        rw [Pi.single_eq_of_ne hu,zero_sub]
        apply Submodule.neg_mem
        obtain ⟨b,hb⟩ := Submodule.Quotient.mk_surjective _ c
        subst c
        have hpRaw : samplePivot (numberedFace e g) (spinTwist e index T) b := by
          rw [←hface]
          exact (mem_topPivots_mk ..).mp hp
        rw [←he,SubsetRows.boundary_single_remove _ U j hj]
        apply Submodule.smul_mem
        apply top_row_preserves_pivots e (index j).1 (numberedFace e g) z
          (by rw [hjd]; exact disjoint_faces e d g hs hne) _ (regularSpins e g)
          (by rw [hjd]; exact disjoint_regular e g d hs.symm hne.symm)
          _ _ (spinTwist_insert e index U j hj) (double_twist e index U g hg)
        apply (mem_topPivots_mk ..).mpr
        simpa only [he] using hpRaw
    · exact zero_suff (one_double_top_absent e index hx hy U cu hdU (r U))
  · push Not at H
    have hu : U≠S := fun he => H a (he ▸ ha) (he ▸ rfl)
    apply zero_suff
    change (Pi.single S v : K.family) U - K.boundary (Pi.single T c) U = 0
    rw [Pi.single_eq_of_ne hu,SubsetRows.boundary_single_other K U T c H,sub_zero]

end Baxter.XYZ.Cech
