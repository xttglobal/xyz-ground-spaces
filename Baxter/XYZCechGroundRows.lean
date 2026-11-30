/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechColumnComponents
import Baxter.XYZCechZeroComparison
import Baxter.XYZCechRenumber
import Baxter.XYZCechSpinSymbol

noncomputable section
namespace Baxter.XYZ.Cech

variable {n k x y : ℕ}
variable (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool) (z : ℝ)

theorem single_face_twist (i : Fin k) :
    spinTwist e index {i} = spectatorTwist (honeycombFace (index i).1) ∘ e := by
  funext j
  let f := honeycombFace (index i).1
  have hi : e j ∈ Set.range f ↔ e j=f 0 ∨ e j=f 1 ∨ e j=f 2 := by
    constructor
    · rintro ⟨a,ha⟩
      fin_cases a <;> tauto
    · rintro (h|h|h)
      · exact ⟨0,h.symm⟩
      · exact ⟨1,h.symm⟩
      · exact ⟨2,h.symm⟩
  simp only [spinTwist,Finset.sum_singleton,Function.comp_apply,spectatorTwist,rowWidth]
  change (1:ℤ)-(if e j=f 0 ∨ e j=f 1 ∨ e j=f 2 then (1:ℕ) else 0) =
    if e j ∈ Set.range f then 0 else 1
  simp only [hi]
  split <;> simp

/-- Read the exterior-zero component of an ambient cochain as a
covector on the originally labelled physical spins. -/
def edgeSymbol : (physicalSubsetRows e index (z:ℂ)).family →ₗ[ℂ] Covector x y :=
  physicalSymbol.comp ((nameLaurent e).toLinearMap.comp
    ((zeroSample (spinTwist e index ∅)).comp (LinearMap.proj ∅)))

def physicalOne : Submodule ℂ (physicalSubsetRows e index (z:ℂ)).family :=
  (physicalColumns e index (z:ℂ)).G 1 0 ⊓ LinearMap.ker ((physicalColumns e index (z:ℂ)).V 1)

private theorem name_one_sample (i : Fin k)
    (b : laurentCycles (spinTwist e index {i}) 0) :
    nameLaurent e (zeroSample _ b.val) ∈ Supported (closedBox (spectatorTwist (honeycombFace (index i).1))) := by
  rw [name_support]
  simpa only [single_face_twist] using zeroSample_support _ b

private theorem one_samples_onto (i : Fin k) (a : Supported (closedBox (spectatorTwist (honeycombFace (index i).1)))) :
    ∃ b : laurentCycles (spinTwist e index {i}) 0, nameLaurent e (zeroSample _ b.val)=a.val := by
  let s := (nameSections e _).symm a
  let s' : Supported (closedBox (spinTwist e index {i})) := ⟨s.val,by simpa only [single_face_twist] using s.property⟩
  obtain ⟨b,hb⟩ := (zeroSections_equiv _).surjective s'
  have h : zeroSample _ b.val=s.val := congrArg Subtype.val hb
  exact ⟨b,by rw [h]; exact congrArg Subtype.val ((nameSections e _).apply_symm_apply a)⟩

theorem edgeSymbol_boundary (v : (physicalSubsetRows e index (z:ℂ)).family) :
    edgeSymbol e index z ((physicalSubsetRows e index (z:ℂ)).boundary v) =
      ∑ i : Fin k, physicalSymbol (equation z (honeycombFace (index i).1) (index i).2
        (nameLaurent e (zeroSample (spinTwist e index {i}) (v {i})))) := by
  let K := physicalSubsetRows e index (z:ℂ)
  change physicalSymbol (nameLaurent e (zeroSample _ (K.boundary v ∅))) = _
  rw [K.boundary_apply,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [SubsetRows.summand,Finset.notMem_empty,insertionSign,Finset.filter_empty,Finset.card_empty,pow_zero,one_smul]
  change physicalSymbol (nameLaurent e (sample _ _ (rowBetween e _ _ _ _ _ (spinTwist_insert e index ∅ i (by simp)) _)))=_
  rw [sample_rowBetween,numberedFace,pulled_equation]
  rfl

theorem edgeSymbol_single (i : Fin k) (b : (laurentColumn (spinTwist e index {i})).space) :
    edgeSymbol e index z ((physicalSubsetRows e index (z:ℂ)).boundary (Pi.single {i} b)) =
      physicalSymbol (equation z (honeycombFace (index i).1) (index i).2 (nameLaurent e (zeroSample _ b))) := by
  rw [edgeSymbol_boundary,Finset.sum_eq_single i]
  · simp
  · intro j _ hn; simp [Pi.single_eq_of_ne (show ({j}:Finset (Fin k)) ≠ {i} by simpa using hn)]
  · simp

variable [NeZero x] [NeZero y]

/-- The physical edge kernel obtained from the signed first horizontal
map on cubical global sections equals the physical ground annihilator. -/
theorem physical_row_image :
    (physicalOne e index z).map ((edgeSymbol e index z).comp (physicalSubsetRows e index (z:ℂ)).boundary) =
      (kagomeGround x y z).dualAnnihilator := by
  let K := physicalSubsetRows e index (z:ℂ)
  rw [kagomeGround_annihilator]
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    change edgeSymbol e index z (K.boundary v) ∈ _
    rw [edgeSymbol_boundary]
    apply Submodule.sum_mem
    intro i _
    let d := (index i).1
    let p := (index i).2
    let f := honeycombFace d
    let b : laurentCycles _ 0 := ⟨v {i},component_cycle e index (z:ℂ) v hv.1 hv.2 {i}⟩
    have hs := name_one_sample e index i b
    have hrow : physicalSymbol (equation z f p (nameLaurent e (zeroSample _ b.val))) ∈
        Submodule.span ℂ (Set.range (fun s => faceFunctional z f s p)) := by
      rw [←origin_column_image]
      exact Submodule.mem_map_of_mem hs
    have hsub : Submodule.span ℂ (Set.range (fun s => faceFunctional z f s p)) ≤ physicalRows x y z d.2 := by
      apply Submodule.span_le.mpr
      rintro _ ⟨s,rfl⟩
      exact Submodule.subset_span ⟨d.1,s,p,rfl⟩
    have inc : physicalRows x y z d.2 ≤ physicalRows x y z false ⊔ physicalRows x y z true := by
      cases d.2
      · exact le_sup_left
      · exact le_sup_right
    exact inc (hsub hrow)
  · suffices h : ∀ t, physicalRows x y z t ≤ (physicalOne e index z).map
        ((edgeSymbol e index z).comp K.boundary) from sup_le (h false) (h true)
    intro t
    apply Submodule.span_le.mpr
    rintro _ ⟨u,s,p,rfl⟩
    let i := index.symm ((u,t),p)
    let a := Finsupp.single (spectatorPower (honeycombFace (u,t)) s) (1:ℂ)
    have ha : a ∈ Supported (closedBox (spectatorTwist (honeycombFace (index i).1))) := by
      simp only [i,Equiv.apply_symm_apply]
      apply Finsupp.single_mem_supported
      rw [spectator_box]
      exact ⟨s,rfl⟩
    obtain ⟨b,hb⟩ := one_samples_onto e index i ⟨a,ha⟩
    have g := single_cycle e index (z:ℂ) 1 0 {i} (by simp) b
    refine ⟨Pi.single {i} b.val,g,?_⟩
    change edgeSymbol e index z (K.boundary (Pi.single {i} b.val))=_
    rw [edgeSymbol_single,hb]
    simpa [i,a] using origin_face_functional (z:ℂ) (honeycombFace (u,t)) p s

end Baxter.XYZ.Cech
