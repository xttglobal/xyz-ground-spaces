/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechHarmonic
import Baxter.XYZCechSpinGrading

/-! Ordinary cohomology in one multidegree, on the finite Laurent
sums of cubical chart representatives. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {n : ℕ}

def laurentCycles (d : LaurentIndex n) (q : ℤ) :=
  laurentGrade d q ⊓ LinearMap.ker (laurentColumn d).D

def laurentBoundaries (d : LaurentIndex n) (q : ℤ) :=
  (laurentGrade d (q-1)).map (laurentColumn d).D

def boxCoefficients (d : LaurentIndex n) (q : ℤ) : Submodule ℂ (Π₀ _ : LaurentIndex n, ℂ) where
  carrier := {v | ∀ k, ¬ harmonicAt (axesAt d k) q → v k = 0}
  zero_mem' _ _ := rfl
  add_mem' {f g} hf hg k hk := by change f k + g k = 0; rw [hf k hk,hg k hk,zero_add]
  smul_mem' a f h k hk := by change a • f k = 0; rw [h k hk,smul_zero]

def columnExtraction (d : LaurentIndex n) :
    (laurentColumn d).space →ₗ[ℂ] (Π₀ _ : LaurentIndex n, ℂ) :=
  DFinsupp.mapRange.linearMap (fun k => (cubeContraction (axesAt d k)).extract)

def columnSection (d : LaurentIndex n) : (Π₀ _ : LaurentIndex n, ℂ) →ₗ[ℂ] (laurentColumn d).space :=
  DFinsupp.mapRange.linearMap (fun k => (cubeContraction (axesAt d k)).sectionMap)

def ordinaryProjection (d : LaurentIndex n) (q : ℤ) :
    laurentCycles d q →ₗ[ℂ] boxCoefficients d q :=
  ((columnExtraction d).domRestrict (laurentCycles d q)).codRestrict _ (fun v k h =>
    cubeExtract_eq_zero _ q (v.val k) (v.property.1 k) h)

theorem ordinary_onto (d : LaurentIndex n) (q : ℤ) :
    Function.Surjective (ordinaryProjection d q) := by
  intro v
  let s := columnSection d v.val
  have hgr : s ∈ laurentGrade d q := by
    intro k
    by_cases h : harmonicAt (axesAt d k) q
    · exact (harmonic_section _ q h (v.val k)).1
    · change (cubeContraction _).sectionMap (v.val k) ∈ _
      simp [v.property k h]
  have hcy : (laurentColumn d).D s = 0 := by
    ext k
    exact (cubeContraction _).closed (v.val k)
  refine ⟨⟨s,hgr,hcy⟩,?_⟩
  apply Subtype.ext
  ext k
  by_cases h : harmonicAt (axesAt d k) q
  · exact (harmonic_section _ q h (v.val k)).2
  · change (cubeContraction _).extract ((cubeContraction _).sectionMap (v.val k)) = v.val k
    simp [v.property k h]

theorem ordinary_kernel (d : LaurentIndex n) (q : ℤ) (v : laurentCycles d q) :
    ordinaryProjection d q v = 0 ↔ v.val ∈ laurentBoundaries d q := by
  constructor
  · intro hz
    let b := DFinsupp.mapRange (fun k => (cubeContraction (axesAt d k)).back)
      (fun k => (cubeContraction (axesAt d k)).back_zero) v.val
    refine ⟨b,fun k => cubeBack_grade _ q (v.val k) (v.property.1 k),?_⟩
    ext k
    have h₀ := congrArg (fun c : boxCoefficients d q => c.val k) hz
    have hc := congrArg (fun c : (laurentColumn d).space => c k) v.property.2
    change (cubeContraction (axesAt d k)).extract (v.val k) = 0 at h₀
    change (monomialCube (axesAt d k)).D (v.val k) = 0 at hc
    change (monomialCube (axesAt d k)).D ((cubeContraction (axesAt d k)).back (v.val k)) = v.val k
    simpa [hc,h₀,(cubeContraction _).back_zero] using (cubeContraction (axesAt d k)).decompose (v.val k)
  · rintro ⟨b,_,hb⟩
    apply Subtype.ext
    ext k
    change (cubeContraction (axesAt d k)).extract (v.val k) = 0
    rw [← hb]
    exact (cubeContraction _).annihilate (b k)

/-- Equality of the box coefficients is sufficient to lift a
first-page comparison to a homogeneous vertical primitive. -/
theorem lift_box_difference (d : LaurentIndex n) (q : ℤ)
    (x y : laurentCycles d q) (h : ordinaryProjection d q x = ordinaryProjection d q y) :
    ∃ b ∈ laurentGrade d (q-1), x.val = (laurentColumn d).D b + y.val := by
  have he : ordinaryProjection d q (x-y) = 0 := by simpa using sub_eq_zero.mpr h
  obtain ⟨b,hb,hxy⟩ := (ordinary_kernel d q (x-y)).mp he
  exact ⟨b,hb,by simp [hxy]⟩

/-- A harmonic class is read on the finite chart in every global axis
and on the Laurent overlap in every residue axis. -/
def readsBox : List Axis → List (Option Bool) → Prop
  | [], [] => True
  | a::as, c::cs => ((c = some false ∧ a.overlaps) ∨ (c = none ∧ a.missing)) ∧ readsBox as cs
  | _, _ => False

theorem extract_on_cell (as : List Axis) (cs : List (Option Bool)) (h : readsBox as cs)
    (v : (monomialCube as).space) :
    (cubeContraction as).extract v = chartCoefficient as cs v := by
  induction as generalizing cs with
  | nil => rfl
  | cons a as ih =>
    cases cs with
    | nil => exact False.elim h
    | cons c cs =>
      obtain ⟨hc,ht⟩ := h
      rcases hc with ⟨rfl,ha⟩ | ⟨rfl,ha⟩
      · change (cubeContraction as).extract (projectBlock a _ v) = chartCoefficient as cs v.val.1
        simpa [projectBlock,ha] using ih cs ht v.val.1
      · have hn : ¬a.overlaps := fun ho => (not_le.mpr ha.1) ho.1
        change (cubeContraction as).extract (projectBlock a _ v) = chartCoefficient as cs v.val.2.2
        simpa [projectBlock,hn,ha] using ih cs ht v.val.2.2

/-- A homogeneous monomial of a physical equation carries the residue
coefficient with multiplier one between compatible ordinary boxes. -/
theorem multiply_ordinary_single (d k : LaurentIndex n) (w p : Fin n → ℕ) (hp : ∀ i,p i ≤ w i)
    (cell : List (Option Bool)) (hs : readsBox (axesAt d k) cell)
    (ht : readsBox (axesAt (addPowers d w) (addPowers k p)) cell)
    (v : (monomialCube (axesAt d k)).space) :
    columnExtraction (addPowers d w) (multiplyMonomial d w p hp (DFinsupp.single k v))
      (addPowers k p) = (cubeContraction (axesAt d k)).extract v := by
  classical
  rw [multiplyMonomial_single]
  change (cubeContraction (axesAt (addPowers d w) (addPowers k p))).extract
    ((DFinsupp.single (β := fun j => (monomialCube (axesAt (addPowers d w) j)).space)
      (addPowers k p) ((shiftCoefficient d k w p hp).map v)) (addPowers k p)) = _
  rw [DFinsupp.single_eq_same,extract_on_cell _ cell ht,extract_on_cell _ cell hs]
  exact (shiftCoefficient d k w p hp).coefficient cell v

end Baxter.XYZ.Cech
