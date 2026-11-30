/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechElimination
import Mathlib.LinearAlgebra.Isomorphisms

/-! Homogeneous cohomology and the physical edge homomorphism of the
finite exterior-column total complex. -/
noncomputable section
namespace Baxter.XYZ.Cech.Columns

variable (T : Columns)

def homogeneous (s : ℤ) : Submodule ℂ T.Cochain where
  carrier := T.grade s
  zero_mem' := fun p => (T.G p _).zero_mem
  add_mem' hv hw p := (T.G p _).add_mem (hv p) (hw p)
  smul_mem' t _ hv p := (T.G p _).smul_mem t (hv p)

def totalCycles (s : ℤ) := T.homogeneous s ⊓ LinearMap.ker T.D

def totalBoundaries (s : ℤ) := ((T.homogeneous (s-1)).map T.D).comap (T.totalCycles s).subtype

abbrev totalCohomology (s : ℤ) := T.totalCycles s ⧸ T.totalBoundaries s

def verticalZero (p : ℕ) := T.G p 0 ⊓ LinearMap.ker (T.V p)

def includeColumn (p : ℕ) : T.C p →ₗ[ℂ] T.Cochain where
  toFun x := (Pi.single p x : T.Cochain)
  map_add' x y := by
    funext i
    by_cases h : i=p
    · subst i; simp
    · simp [Pi.single_eq_of_ne h]
  map_smul' t x := by
    funext i
    by_cases h : i=p
    · subst i; simp
    · simp [Pi.single_eq_of_ne h]

def physicalCocycle : T.verticalZero 0 →ₗ[ℂ] T.totalCycles 0 :=
  ((T.includeColumn 0).domRestrict (T.verticalZero 0)).codRestrict _ fun b => by
    constructor
    · intro p
      by_cases hp : p=0
      · subst p; simpa [includeColumn] using b.property.1
      · simp [includeColumn,Pi.single_eq_of_ne hp]
    · change T.D (Pi.single 0 b.val)=0
      funext p
      by_cases hp : p=0
      · subst p; simp [show T.V 0 b.val=0 from b.property.2]
      · simp [Pi.single_eq_of_ne hp]

def physicalClass : T.verticalZero 0 →ₗ[ℂ] T.totalCohomology 0 :=
  (T.totalBoundaries 0).mkQ.comp T.physicalCocycle

theorem physicalClass_onto
    (edge : ∀ v : T.Cochain, T.grade 0 v → T.D v=0 →
      ∃ a : T.Cochain, T.grade (-1) a ∧ T.bounded 0 (v-T.D a) ∧ T.D (v-T.D a)=0) :
    Function.Surjective T.physicalClass := by
  intro c
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨a,ha,hb,hz⟩ := edge v.val v.property.1 v.property.2
  let w := v.val-T.D a
  have gD : T.grade 0 (T.D a) := by simpa using T.D_grade ha
  have gw : T.grade 0 w := fun p => (T.G p _).sub_mem (v.property.1 p) (gD p)
  have hV : T.V 0 (w 0)=0 := by simpa only [D_apply,hb 1 (by decide),map_zero,add_zero,Pi.zero_apply] using congrFun hz 0
  let b : T.verticalZero 0 := ⟨w 0,by simpa using gw 0,hV⟩
  refine ⟨b,?_⟩
  change (T.totalBoundaries 0).mkQ (T.physicalCocycle b) = (T.totalBoundaries 0).mkQ v
  apply (Submodule.Quotient.eq _).mpr
  change ∃ t ∈ T.homogeneous (0-1), T.D t = (T.physicalCocycle b).val - v.val
  refine ⟨-a,(T.homogeneous (-1)).neg_mem ha,?_⟩
  have hw : (T.physicalCocycle b).val=w := by
    funext p
    by_cases hp : p=0
    · subst p; simp [physicalCocycle,includeColumn,b]
    · change (Pi.single 0 b.val : T.Cochain) p = w p
      simp [Pi.single_eq_of_ne hp,show w p=0 from hb p (Nat.pos_of_ne_zero hp)]
  rw [hw,map_neg]
  dsimp [w]
  abel

/-- Vanishing of the physical edge class means that this column is a
horizontal differential of a global exterior-one section. -/
theorem physicalClass_kernel
    (edge : ∀ v : T.Cochain, T.grade (-1) v → T.bounded 0 (T.D v) →
      ∃ c ∈ T.G 1 0,T.V 1 c=0 ∧ T.D v 0=T.H 0 c) (b : T.verticalZero 0) :
    T.physicalClass b=0 ↔ ∃ c : T.verticalZero 1,T.H 0 c.val=b.val := by
  constructor
  · intro hb
    obtain ⟨v,hv,he⟩ := (Submodule.Quotient.mk_eq_zero _).mp hb
    have he' : T.D v=Pi.single 0 b.val := he
    have low : T.bounded 0 (T.D v) := by
      intro p hp
      rw [he',Pi.single_eq_of_ne (by omega)]
    obtain ⟨c,hc,zc,h₀⟩ := edge v hv low
    exact ⟨⟨c,hc,zc⟩,by rw [←h₀,he',Pi.single_eq_same]⟩
  · rintro ⟨c,hc⟩
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨Pi.single 1 c.val,?_,?_⟩
    · intro p
      by_cases hp : p=1
      · subst p; simpa using c.property.1
      · simp [Pi.single_eq_of_ne hp]
    · change T.D (Pi.single 1 c.val)=Pi.single 0 b.val
      funext p
      rcases p with _|p
      · simp [hc]
      · cases p with
        | zero => simp [show T.V 1 c.val=0 from c.property.2]
        | succ p => simp

end Baxter.XYZ.Cech.Columns
