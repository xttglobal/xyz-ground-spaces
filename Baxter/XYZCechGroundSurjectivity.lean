/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechTotal
import Baxter.XYZCechGroundRows
import Baxter.XYZCechPhysicalEdge

noncomputable section
namespace Baxter.XYZ.Cech

variable {n k x y : ℕ} [NeZero x] [NeZero y]
variable (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool) (z : ℝ)

/-- The exterior-zero vertical cocycles are precisely the standard physical
covectors, with the original spin labelling. -/
def edgeCoordinates : (physicalColumns e index (z:ℂ)).verticalZero 0 ≃ₗ[ℂ] Covector x y := by
  classical
  let P := physicalColumns e index (z:ℂ)
  let K := physicalSubsetRows e index (z:ℂ)
  let oneJ : Monomial (Edge x y) := fun _ => 1
  have twist : spinTwist e index ∅=oneJ ∘ e := by funext i; simp [spinTwist,oneJ]
  let coord (b : P.verticalZero 0) : Supported (closedBox oneJ) :=
    ⟨nameLaurent e (zeroSample _ (b.val ∅)),(name_support e _ _).mpr (by
      rw [←twist]
      exact zeroSample_support _ ⟨b.val ∅,component_cycle e index (z:ℂ) b.val b.property.1 b.property.2 ∅⟩)⟩
  apply LinearEquiv.ofBijective ((edgeSymbol e index z).domRestrict (P.verticalZero 0))
  constructor
  · intro b c he
    have h := (physicalSections (J:=Edge x y)).injective (a₁:=coord b) (a₂:=coord c) he
    have hc := (nameLaurent e).injective (congrArg Subtype.val h)
    let atEmpty (b : P.verticalZero 0) : laurentCycles (spinTwist e index ∅) 0 :=
      ⟨b.val ∅,component_cycle e index (z:ℂ) b.val b.property.1 b.property.2 ∅⟩
    have h0 := (zeroSections_equiv _).injective (a₁:=atEmpty b) (a₂:=atEmpty c) (Subtype.ext hc)
    apply Subtype.ext
    funext S
    by_cases hS : S=∅
    · subst S; exact congrArg Subtype.val h0
    · have hn : S.card≠0 := fun hh => hS (Finset.card_eq_zero.mp hh)
      rw [(b.property.1 S).2 hn,(c.property.1 S).2 hn]
  · intro l
    let a := (physicalSections (J:=Edge x y)).symm l
    let r := (nameSections e oneJ).symm a
    let r' : Supported (closedBox (spinTwist e index ∅)) := ⟨r.val,by rw [twist]; exact r.property⟩
    let b := (zeroSections_equiv _).symm r'
    have hb : zeroSample _ b.val = r.val := congrArg Subtype.val ((zeroSections_equiv _).apply_symm_apply r')
    have hs := single_cycle e index (z:ℂ) 0 0 ∅ (by simp) b
    refine ⟨⟨Pi.single ∅ b.val,hs⟩,?_⟩
    change physicalSymbol (nameLaurent e (zeroSample _ ((Pi.single ∅ b.val : K.family) ∅)))=l
    rw [Pi.single_eq_same,hb]
    have he := congrArg Subtype.val ((nameSections e oneJ).apply_symm_apply a)
    change nameLaurent e r.val=a.val at he
    rw [he]
    exact (physicalSections (J:=Edge x y)).apply_symm_apply l

/-- Edge class of a physical covector in the Čech--Koszul total
cohomology at ambient spin weight one. -/
def groundEdge : Covector x y →ₗ[ℂ] (physicalColumns e index (z:ℂ)).totalCohomology 0 :=
  ((physicalColumns e index (z:ℂ)).physicalClass).comp (edgeCoordinates e index z).symm.toLinearMap

theorem groundEdge_onto (hx : 2 ≤ x) (hy : 2 ≤ y) : Function.Surjective (groundEdge e index z) := by
  change Function.Surjective (⇑(physicalColumns e index (z:ℂ)).physicalClass ∘ ⇑(edgeCoordinates e index z).symm)
  apply Function.Surjective.comp _ (edgeCoordinates e index z).symm.surjective
  apply Columns.physicalClass_onto
  intro v hg hz
  obtain ⟨a,ha,_,hb,he⟩ := physical_edge_surjective e index (z:ℂ) hx hy v hg hz
  exact ⟨a,ha,hb,he⟩

end Baxter.XYZ.Cech
