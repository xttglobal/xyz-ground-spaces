/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechUpperDetection
import Baxter.XYZCechMissingPair

noncomputable section
namespace Baxter.XYZ.Cech

variable {n k x y : ℕ} [NeZero x] [NeZero y]
variable (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool) (z : ℂ)

omit [NeZero x] [NeZero y] in
/-- Taking top ordinary cohomology annihilates the vertical differential
of every homogeneous penultimate Čech representative, including its column sign. -/
theorem sample_vertical_boundary (p : ℕ) (t : (physicalColumns e index z).C p)
    (gt : t ∈ (physicalColumns e index z).G p ((n:ℤ)-1)) :
    topFamilyMap e index z ((physicalColumns e index z).V p t) = 0 := by
  let P := physicalColumns e index z
  have hg : P.V p t ∈ P.G p n := by simpa using P.gv p ((n:ℤ)-1) t gt
  have hz := P.vv p t
  funext S
  let c : laurentCycles (spinTwist e index S) n :=
    ⟨(P.V p t) S, component_cycle e index z _ hg hz S⟩
  change topSample _ c.val = 0
  apply (topSample_exact _ c).mpr
  refine ⟨(-1:ℂ)^p • t S,Submodule.smul_mem _ _ ((gt S).1),?_⟩
  exact map_smul _ _ _

/-- Higher incoming classes in ordinary degree `n` that are killed by the first
differential lift through the physical source term with two doubled faces. -/
theorem doubled_critical_lift (hx : 2 ≤ x) (hy : 2 ≤ y)
    (v : (physicalColumns e index z).C (n+1))
    (hg : v ∈ (physicalColumns e index z).G (n+1) n)
    (hz : (physicalColumns e index z).V (n+1) v=0)
    (hb : ∃ t ∈ (physicalColumns e index z).G n ((n:ℤ)-1),
      (physicalColumns e index z).H n v = (physicalColumns e index z).V n t) :
    (physicalColumns e index z).lifted (n+1) n v := by
  classical
  let P := physicalColumns e index z
  let L := physicalSubsetRows e index z
  let K := topExterior e index z
  let a := topFamilyMap e index z v
  have ga (S : Finset (Fin k)) (h : S.card≠n+1) : a S=0 := by
    change topSample _ (v S) = 0
    rw [(hg S).2 h,map_zero]
  have za : K.boundary a=0 := by
    obtain ⟨t,gt,ht⟩ := hb
    rw [←topFamilyMap_chain]
    change topFamilyMap e index z (P.H n v)=0
    rw [ht]
    exact sample_vertical_boundary e index z n t gt
  obtain ⟨y,hy'⟩ := upper_row_exact e index z hx hy a ga za
  choose b hbc using fun S => topSample_onto_cycles (spinTwist e index S) (y S)
  let c : L.family := fun S => if S.card=n+2 then (b S).val else 0
  have gc : c ∈ P.G (n+2) n := by
    intro S
    by_cases hh : S.card=n+2
    · refine ⟨?_,fun hn => (hn hh).elim⟩
      change c S ∈ laurentGrade (spinTwist e index S) n
      rw [show c S=(b S).val from if_pos hh]
      exact (b S).property.1
    · simp [c,hh]
  have zc : P.V (n+2) c=0 := by
    funext S
    change (-1:ℂ)^(n+2) • (laurentColumn _).D (c S) = 0
    by_cases hh : S.card=n+2 <;> simp [c,hh,show (laurentColumn _).D (b S).val=0 from (b S).property.2]
  apply lifted_after_row e index z (n+1) n v hg c gc zc
  intro U hu
  have gd := Submodule.sub_mem _ hg (P.gh (n+1) n _ gc)
  have zd : P.V (n+1) (v-P.H (n+1) c)=0 := by rw [map_sub,P.vh,hz,zc,map_zero,neg_zero,sub_zero]
  let delta : laurentCycles (spinTwist e index U) n := ⟨v U-L.boundary c U,component_cycle e index z _ gd zd U⟩
  apply (topSample_exact _ delta).mp
  change topSample _ (v U-L.boundary c U)=0
  rw [map_sub,sub_eq_zero]
  change a U = topFamilyMap e index z (L.boundary c) U
  rw [topFamilyMap_chain,←hy',K.boundary_apply,K.boundary_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j∈U
  · simp [SubsetRows.summand,hj]
  · have hc' : (insert j U).card=n+2 := by rw [Finset.card_insert_of_notMem hj,hu]
    simp only [SubsetRows.summand,dif_neg hj,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply]
    change _ = insertionSign U j • K.row U j hj (topSample _ (c (insert j U)))
    rw [show c (insert j U)=(b (insert j U)).val by simp [c,hc'],hbc]

omit [NeZero x] [NeZero y] in
theorem physical_grade_negative : (physicalColumns e index z).G 0 (-1) = ⊥ := by
  apply le_bot_iff.mp
  intro v hv
  change v=0
  funext S
  apply DFinsupp.ext
  intro m
  have h := (hv S).1 m
  change (v S) m = 0
  simpa [cubeGrade_bounds _ (-1) (Or.inl (by decide))] using h

/-- At the physical edge, every total boundary is already the
signed horizontal image of a global one-equation column. -/
theorem physical_edge_injective (hx : 2 ≤ x) (hy : 2 ≤ y)
    (v : (physicalColumns e index z).Cochain)
    (hg : (physicalColumns e index z).grade (-1) v)
    (hz : (physicalColumns e index z).bounded 0 ((physicalColumns e index z).D v)) :
    ∃ c ∈ (physicalColumns e index z).G 1 0, (physicalColumns e index z).V 1 c=0 ∧
      (physicalColumns e index z).D v 0=(physicalColumns e index z).H 0 c := by
  let P := physicalColumns e index z
  apply Columns.edge_injective P (physical_grade_negative e index z) _ k v hg _ hz
  · intro r w gw zw hw
    have cnt := spin_count e
    by_cases hi : r+2=n+1
    · have hn : n=r+1 := by omega
      clear cnt hi
      subst n
      have g := doubled_critical_lift e index z hx hy w (by simpa using gw) zw (by simpa using hw)
      simpa using g
    · by_cases hm : r+2+2=n
      · have he : (n:ℤ)-3 = r+1 := by omega
        exact he ▸ missing_critical_lift e index z hx hy (r+2) hm w (he ▸ gw) zw
      · have he : ((r+2:ℕ):ℤ)-1=r+1 := by push_cast; ring
        simpa only [he] using ordinary_lift_incoming_noncritical e index z hx hy (r+2)
          (by omega) (by omega) (by omega) w (by simpa only [he] using gw) zw
  · intro p hp
    funext S
    have hl := Finset.card_le_univ S
    simp only [Fintype.card_fin] at hl
    exact ((hg p) S).2 (by omega)

end Baxter.XYZ.Cech
