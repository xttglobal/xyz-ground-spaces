/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechCornerResidue
import Baxter.XYZCechFoldProjection
import Baxter.XYZKagomeAmbientTraceBlock

noncomputable section
namespace Baxter.XYZ.Cech

variable {n k x y : ℕ} (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool) (z : ℂ)

private theorem physical_off (b : (physicalColumns e index z).verticalZero 0) (S : Finset (Fin k))
    (h : S≠∅) : b.val S=0 :=
  (b.property.1 S).2 (fun he => h (Finset.card_eq_zero.mp he))

theorem physical_corner_trace (b : (physicalColumns e index z).verticalZero 0) (w : foldedFamily e index z) :
    physicalExteriorTrace e index b.val w =
      cornerResidue (sample _ (List.replicate n none) (w Finset.univ)) (zeroSample _ (b.val ∅)) := by
  classical
  rw [physicalExteriorTrace,Finset.sum_eq_single (∅ : Finset (Fin k))]
  · rw [laurent_sign_zero _ _ ((b.property.1 ∅).1),spinColumnPair_zero_top _ _ _ _ ((b.property.1 ∅).1)]
    have hU : (∅ : Finset (Fin k))ᶜ=Finset.univ := Finset.compl_empty
    simp [wedgeOrientation]
    exact congrArg (fun t => cornerResidue (sample (spinTwist e index t) (List.replicate n none) (w t))
      (zeroSample _ (b.val ∅))) hU
  · intro s _ hs
    rw [physical_off e index z b s hs,map_zero,map_zero,LinearMap.zero_apply,mul_zero]
  · simp

private theorem physical_fold_closed (b : (physicalColumns e index z).verticalZero 0) :
    foldedD e index z b.val=0 := by
  let K := physicalSubsetRows e index z
  funext S
  have hz := (component_cycle e index z b.val b.property.1 b.property.2 S).2
  change (-1:ℂ)^S.card • (laurentColumn _).D (b.val S)+K.boundary b.val S=0
  rw [show (laurentColumn _).D (b.val S)=0 from hz,smul_zero,zero_add,K.boundary_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i∈S
  · simp [SubsetRows.summand,hi]
  · simp [SubsetRows.summand,hi,physical_off e index z b (insert i S) (Finset.insert_nonempty _ _).ne_empty]

private theorem physical_foldPart (b : (physicalColumns e index z).verticalZero 0) :
    foldPart e index z 0 b.val=((physicalColumns e index z).physicalCocycle b).val := by
  let P := physicalColumns e index z
  funext p S
  apply sample_ext_length
  intro c hc
  rw [foldPart_read e index z 0 b.val p S c hc]
  by_cases hp : p=0
  · subst p
    have h₀ : (P.physicalCocycle b).val 0=b.val := by simp [Columns.physicalCocycle,Columns.includeColumn]
    change _=sample _ c ((P.physicalCocycle b).val 0 S)
    rw [h₀]
    split_ifs with h
    · rfl
    · by_cases hs : S.card=0
      · exact ((cell_cochains_graded _ _ _).mp ((b.property.1 S).1) c hc (by simpa [hs] using h)).symm
      · rw [(b.property.1 S).2 hs,map_zero]
  · have h₀ : (P.physicalCocycle b).val p=0 := by
      change (Pi.single 0 b.val : P.Cochain) p=0
      exact Pi.single_eq_of_ne hp _
    change _=sample _ c ((P.physicalCocycle b).val p S)
    rw [h₀]
    change _=sample _ c 0
    rw [map_zero]
    split_ifs with h
    · rw [(b.property.1 S).2 (fun he => hp (h.1.symm.trans he)),map_zero]
    · rfl

private theorem foldCycle_top (w : foldedFamily e index z) (hw : foldedD e index z w=0) :
    sample _ (List.replicate n none) ((foldCycle e index z ((n:ℤ)-k) w hw).val k Finset.univ) =
      sample _ (List.replicate n none) (w Finset.univ) := by
  rw [show (foldCycle e index z ((n:ℤ)-k) w hw).val=foldPart e index z ((n:ℤ)-k) w from rfl,
    foldPart_read _ _ _ _ _ _ _ _ (by simp),if_pos]
  constructor
  · simp
  · simp [cellDegree]

private theorem physical_boundary_of_folded (b : (physicalColumns e index z).verticalZero 0)
    (a : foldedFamily e index z) (ha : foldedD e index z a=b.val) :
    (physicalColumns e index z).physicalClass b=0 := by
  let P := physicalColumns e index z
  change Submodule.Quotient.mk (p:=P.totalBoundaries 0) (P.physicalCocycle b)=0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change ∃ v, P.grade (0-1) v ∧ P.D v=(P.physicalCocycle b).val
  rw [show (0:ℤ)-1= -1 by decide]
  refine ⟨foldPart e index z (-1) a,foldPart_grade e index z (-1) a,?_⟩
  change (physicalColumns e index z).D _=_
  rw [foldPart_chain,ha,show (-1:ℤ)+1=0 by decide,physical_foldPart]

/-- The degree-zero physical class vanishes if the scalar top Laurent
residue vanishes against every homogeneous complementary total cycle.
The negative scalar is tested in total degree n-k. -/
theorem physicalClass_zero_from_complete_trace (complete : (ambientDualChain e index z).complete)
    (b : (physicalColumns e index z).verticalZero 0)
    (van : ∀ w : (physicalColumns e index z).totalCycles ((n:ℤ)-k),
      cornerResidue (sample _ (List.replicate n none) (w.val k Finset.univ)) (zeroSample _ (b.val ∅))=0) :
    (physicalColumns e index z).physicalClass b=0 := by
  let C := ambientBlock e index z
  have closed : C.traceFold.d b.val=0 := (traceFold_cycle C b.val).mpr (physical_fold_closed e index z b)
  have rad := dual_radical (C:=C.traceFold) (E:=C.fold) (ambientDualChain e index z) complete b.val closed
  have bound : ∃ u,C.traceFold.d u=b.val := rad.mp (by
    intro w hw
    change ambientPair e index b.val w=0
    rw [ambientPair_eval,physical_corner_trace]
    have hfold : foldedD e index z w=0 := hw
    have ht := van (foldCycle e index z ((n:ℤ)-k) w hfold)
    rwa [foldCycle_top] at ht)
  obtain ⟨a,ha⟩ := (traceFold_boundary C b.val).mp bound
  exact physical_boundary_of_folded e index z b a ha

end Baxter.XYZ.Cech
