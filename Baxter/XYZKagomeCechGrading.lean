/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCechAxis
import Mathlib.Algebra.Homology.HomologicalComplex

/-! The cochain grading by the number of intersection coordinates. -/
noncomputable section
open CategoryTheory
namespace Baxter.XYZ.Cech

private def blockGrade (a : Axis) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (P Q : Submodule ℂ V) : Submodule ℂ (chartBlock a V) where
  carrier := {x | x.val.1 ∈ P ∧ x.val.2.1 ∈ P ∧ x.val.2.2 ∈ Q}
  zero_mem' := by simp
  add_mem' := by rintro x y ⟨hx,hy,hz⟩ ⟨hx',hy',hz'⟩; exact ⟨P.add_mem hx hx',P.add_mem hy hy',Q.add_mem hz hz'⟩
  smul_mem' := by rintro r x ⟨hx,hy,hz⟩; exact ⟨P.smul_mem r hx,P.smul_mem r hy,Q.smul_mem r hz⟩

def cubeGrade : (as : List Axis) → ℤ → Submodule ℂ (monomialCube as).space
  | [], q => if q=0 then ⊤ else ⊥
  | a :: as, q => blockGrade a (cubeGrade as q) (cubeGrade as (q-1))

theorem cubeD_grade (as : List Axis) (q : ℤ) (v : (monomialCube as).space)
    (hv : v ∈ cubeGrade as q) : (monomialCube as).D v ∈ cubeGrade as (q+1) := by
  induction as generalizing q with
  | nil => exact Submodule.zero_mem _
  | cons a as ih =>
    obtain ⟨hl,hr,ho⟩ := hv
    have h_o := ih (q-1) v.val.2.2 ho
    rw [sub_add_cancel] at h_o
    refine ⟨ih q _ hl, ih q _ hr,?_⟩
    change v.val.2.1-v.val.1-(monomialCube as).D v.val.2.2 ∈ cubeGrade as (q+1-1)
    rw [add_sub_cancel_right]
    exact (cubeGrade as q).sub_mem ((cubeGrade as q).sub_mem hr hl) h_o

private def gradedD (as : List Axis) (q : ℤ) :
    ModuleCat.of ℂ (cubeGrade as q) ⟶ ModuleCat.of ℂ (cubeGrade as (q+1)) :=
  ModuleCat.ofHom (((monomialCube as).D.domRestrict (cubeGrade as q)).codRestrict _
    (fun v => cubeD_grade as q v.val v.property))

/-- The cochain complex for a single Laurent-exponent tuple, with
one column for each number of overlap factors. -/
def gradedCube (as : List Axis) : CochainComplex (ModuleCat ℂ) ℤ :=
  CochainComplex.of _ (gradedD as) (fun q => by
    ext v
    exact (monomialCube as).square v.val)

theorem cubeGrade_bounds (as : List Axis) (q : ℤ) (out : q<0 ∨ (as.length:ℤ)<q) :
    cubeGrade as q = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  induction as generalizing q with
  | nil =>
    have hq : q ≠ 0 := by simp at out; omega
    simpa [cubeGrade,hq] using hv
  | cons a as ih =>
    obtain ⟨hl,hr,ho⟩ := hv
    have hq : q<0 ∨ (as.length:ℤ)<q := by simp at out; omega
    have hp : q-1<0 ∨ (as.length:ℤ)<q-1 := by simp at out; omega
    apply Subtype.ext
    exact Prod.ext (ih q hq hl) (Prod.ext (ih q hq hr) (ih (q-1) hp ho))

end Baxter.XYZ.Cech
