/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeKoszulRestriction
import Baxter.XYZKagomeZeroWedge

noncomputable section
namespace Baxter.XYZ.Cech.WedgeBlock

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

def PreservesZeroForm (φ : R →ₐ[ℂ] S) (rs : List R) (ss : List S)
    (F : Restriction φ (chart rs) (chart ss)) : Prop :=
  ∀ r, F.base.map (zeroForm rs r)=zeroForm ss (φ r)

theorem restriction_zeroForm (φ : R →ₐ[ℂ] S) (rows : List (RowChange φ)) :
    PreservesZeroForm φ (rows.map RowChange.source) (rows.map RowChange.target) (restriction φ rows) := by
  intro r
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    apply Prod.ext ih
    change ((chart (rows.map RowChange.target)).scalar row.scale).act ((restriction φ rows).base.map 0)=0
    rw [map_zero,map_zero]

/-- The coefficient and generator transition on a concrete sequence of
face rows, with its action on exterior degree zero retained. -/
def zeroRestrictionOn {ι : Type} (φ : R →ₐ[ℂ] S) (src : ι → R) (dst scale : ι → S)
    (h : ∀ i, φ (src i) = scale i * dst i) (indices : List ι) :
    {F : Restriction φ (chart (indices.map src)) (chart (indices.map dst)) //
      PreservesZeroForm φ (indices.map src) (indices.map dst) F} := by
  let c : ι → RowChange φ := fun i => ⟨src i,dst i,scale i,h i⟩
  let rows := indices.map c
  let lifted : {F : Restriction φ (chart (rows.map RowChange.source)) (chart (rows.map RowChange.target)) //
      PreservesZeroForm φ (rows.map RowChange.source) (rows.map RowChange.target) F} :=
    ⟨restriction φ rows,restriction_zeroForm φ rows⟩
  have hs : rows.map RowChange.source=indices.map src := by simp [rows,c,List.map_map,Function.comp_def]
  have ht : rows.map RowChange.target=indices.map dst := by simp [rows,c,List.map_map,Function.comp_def]
  rw [←hs,←ht]
  exact lifted

end Baxter.XYZ.Cech.WedgeBlock
