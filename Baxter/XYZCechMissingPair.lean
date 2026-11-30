/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechMissingSupport
import Baxter.XYZCechPhysicalEdge

noncomputable section
namespace Baxter.XYZ.Cech

variable {x y n k : ℕ} [NeZero x] [NeZero y]
variable (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool) (z : ℂ)

omit [NeZero x] [NeZero y] in
/-- A double at a face disjoint from the hole lifts one prescribed mixed
ordinary class. The claim is simultaneous over all mixed exterior summands. -/
theorem missing_single_source (hx : 2 ≤ x) (hy : 2 ≤ y) (S : Finset (Fin k))
    (hS : missingSubset index S) (v : laurentCycles (spinTwist e index S) ((n:ℤ)-3)) :
    ∃ (T : Finset (Fin k)) (b : laurentCycles (spinTwist e index T) ((n:ℤ)-3)),
      T.card = S.card+1 ∧ ∀ (U : Finset (Fin k)) (d' : Cell x y × Bool),
        (∀ t, (vertexOccupation index U t).val = holeProfile d' t) →
        mixedBaseline _ (regularSpins e d') ((physicalSubsetRows e index z).boundary (Pi.single T b.val) U) =
          mixedBaseline _ (regularSpins e d') ((Pi.single S v.val : (physicalSubsetRows e index z).family) U) := by
  classical
  let K := physicalSubsetRows e index z
  obtain ⟨d,hd⟩ := (missing_profile_iff index S).mp hS
  obtain ⟨u,hside,hR⟩ := outside_hole e hx hy d
  have hdu : u ≠ d := fun he => hside (congrArg Prod.snd he)
  obtain ⟨l,_,hn⟩ := occupation_one index S u (Fin.ext (by simpa [holeProfile,hdu,hside] using hd u))
  let a := index.symm (u,!l)
  let T := insert a S
  have ha : a ∉ S := hn
  have hA : (index a).1 = u := by simp [a]
  let R := regularSpins e d
  let t (p : Bool) := if p=(index a).2 then
    (insertionSign S a)⁻¹ • mixedBaseline _ R v.val else 0
  have w := spinTwist_insert e index S a ha
  obtain ⟨B,hB⟩ := mixed_pair_preimage e (index a).1 z (spinTwist e index T) (spinTwist e index S)
    w R (by simpa [hA] using hR) (hole_twist e index S d hd) t
  let b : laurentCycles (spinTwist e index T) ((n:ℤ)-3) :=
    ⟨B.val,by simpa [R,mixedQ_regular] using B.property⟩
  let key := mixedPower R (fun _ => false)
  have hcoeff (p) :
      equation z (numberedFace e (index a).1) p (sample _ (mixedCell R) b.val) key = t p := by
    have H := hB p
    change sample _ (mixedCell R) (rowBetween e z (index a).1 p _ _ w B.val) key = _ at H
    rw [sample_rowBetween] at H
    exact H
  refine ⟨T,b,Finset.card_insert_of_notMem ha,?_⟩
  intro U d' hd'
  by_cases hrem : ∃ j ∉ U, insert j U = T
  · obtain ⟨j,hj,he⟩ := hrem
    have same := same_face_of_missing_removals index S U a j ha hj he.symm d hd
      (hA ▸ hdu) ((missing_profile_iff index U).mpr ⟨d',hd'⟩)
    have hz := occupation_insert index S a ha d
    change (vertexOccupation index T d).val = _ at hz
    rw [← he,occupation_insert index U j hj d] at hz
    have hD : d'=d := by
      by_contra no
      rw [hd,hd',same] at hz
      simp [holeProfile,Ne.symm no] at hz
      split_ifs at hz
    subst d'
    by_cases hja : j = a
    · subst j
      have hUS : U=S := by
        have H := congrArg (Finset.erase · a) he
        simpa [T,Finset.erase_insert hj,Finset.erase_insert ha] using H
      subst U
      rw [Pi.single_eq_same]
      change sample _ (mixedCell R) _ key = _
      rw [sample_single_remove e index z S T a ha he,Finsupp.smul_apply,hcoeff]
      simp [t,R,sign_inv]
    · have hUS : U ≠ S := by
        rintro rfl
        have hm : j ∈ T := he ▸ Finset.mem_insert_self j U
        change j ∈ insert a U at hm
        simp [hj,hja] at hm
      have hpar : (index j).2 ≠ (index a).2 :=
        fun h => hja (index.injective (Prod.ext same.symm h))
      rw [Pi.single_eq_of_ne hUS,map_zero]
      change sample _ (mixedCell R) _ key = 0
      rw [sample_single_remove e index z U T j hj he,Finsupp.smul_apply,← same,hcoeff]
      simp [t,hpar]
  · push Not at hrem
    rw [SubsetRows.boundary_single_other K U T b.val hrem,map_zero]
    have hUS : U ≠ S := fun h => hrem a (h ▸ ha) (h ▸ rfl)
    simp [Pi.single_eq_of_ne hUS]

private theorem absent_missing_exact (hx : 2 ≤ x) (hy : 2 ≤ y) (U : Finset (Fin k))
    (hu : U.card+2=n) (hh : ¬missingSubset index U)
    (v : laurentCycles (spinTwist e index U) ((n:ℤ)-3)) :
    v.val ∈ laurentBoundaries _ ((n:ℤ)-3) := by
  apply (ordinary_kernel _ _ v).mp
  apply Subtype.ext
  ext m
  apply cubeExtract_eq_zero _ _ (v.val m) (v.property.1 m)
  intro h
  have hc := spin_count e
  have hs : 4 ≤ x*y := by nlinarith
  have hdeg : (U.card:ℤ)-1=(n:ℤ)-3 := by omega
  rcases incoming_subset_types e index hx hy U m (by simpa only [hdeg] using h) with h₁|h₂|h₃
  · omega
  · have := h₂.1
    omega
  · exact hh h₃.2

/-- The lower of the two possible higher incoming rows vanishes on E₂.
The primitives are physical homogeneous Čech--Koszul cochains. -/
theorem missing_critical_lift (hx : 2 ≤ x) (hy : 2 ≤ y) (p : ℕ) (hp : p+2=n)
    (v : (physicalColumns e index z).C p)
    (hg : v ∈ (physicalColumns e index z).G p ((n:ℤ)-3))
    (hz : (physicalColumns e index z).V p v = 0) :
    (physicalColumns e index z).lifted p ((n:ℤ)-3) v := by
  classical
  let K := physicalSubsetRows e index z
  let P := physicalColumns e index z
  apply sum_component_lifts e index z p ((n:ℤ)-3) _ v hg hz
  intro S hs a
  let w : P.C p := Pi.single S a.val
  obtain ⟨gw,zw⟩ := single_cycle e index z p ((n:ℤ)-3) S hs a
  by_cases h : missingSubset index S
  · obtain ⟨T,b,ht,matchU⟩ := missing_single_source e index z hx hy S h a
    let c : K.family := Pi.single T b.val
    obtain ⟨gc,zc⟩ := single_cycle e index z (p+1) ((n:ℤ)-3) T (by omega) b
    apply lifted_after_row e index z p _ w gw c gc zc
    intro U hu
    have gu : w - P.H p c ∈ P.G p ((n:ℤ)-3) := Submodule.sub_mem _ gw (P.gh p _ _ gc)
    have zw' : P.V p w = 0 := zw
    have zc' : P.V (p+1) c = 0 := zc
    have zu : P.V p (w-P.H p c)=0 := by rw [map_sub,P.vh,zw',zc',map_zero,neg_zero,sub_zero]
    let delta : laurentCycles (spinTwist e index U) ((n:ℤ)-3) :=
      ⟨w U-K.boundary c U,component_cycle e index z _ gu zu U⟩
    by_cases hh : missingSubset index U
    · obtain ⟨d,hd⟩ := (missing_profile_iff index U).mp hh
      let delta' : laurentCycles (spinTwist e index U) (mixedQ (regularSpins e d)) :=
        ⟨delta.val,by rw [mixedQ_regular]; exact delta.property⟩
      have H := (mixedBaseline_exact _ _ (hole_twist e index U d hd) delta').mp (by
        change mixedBaseline _ _ (w U - K.boundary c U) = 0
        rw [map_sub,sub_eq_zero]
        exact (matchU U d hd).symm)
      simpa [mixedQ_regular,delta',delta] using H
    · exact absent_missing_exact e index hx hy U (by omega) hh delta
  · apply lift_components e index z p _ w gw
    intro U hu
    by_cases he : U=S
    · subst U
      simpa [w] using absent_missing_exact e index hx hy S (by omega) h a
    · simp [w,Pi.single_eq_of_ne he]

end Baxter.XYZ.Cech
