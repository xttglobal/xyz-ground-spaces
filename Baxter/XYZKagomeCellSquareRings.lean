/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCellRestriction
import Mathlib.RingTheory.Localization.BaseChange

/-! The four coefficient maps and their universal module localizations
in the augmented two-open square above a cubical chart. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {G : Type*} [AddCommGroup G]

theorem characterInclusion_comp {P Q T : AddSubmonoid G} (h : P≤Q) (g : Q≤T)
    (x : AddMonoidAlgebra ℂ P) : characterInclusion g (characterInclusion h x)=characterInclusion (h.trans g) x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single a r => simp [characterInclusion]; rfl

def refineAlgebra {P Q T : AddSubmonoid G} (h : P≤Q) (g : Q≤T) :
    letI := (characterInclusion h).toAlgebra
    letI := (characterInclusion (h.trans g)).toAlgebra
    AddMonoidAlgebra ℂ Q →ₐ[AddMonoidAlgebra ℂ P] AddMonoidAlgebra ℂ T := by
  letI := (characterInclusion h).toAlgebra
  letI := (characterInclusion (h.trans g)).toAlgebra
  exact { toRingHom := characterInclusion g, commutes' := characterInclusion_comp h g }

private theorem refine_localized {P Q T : AddSubmonoid G} (h : P≤Q) (g : Q≤T) (a : P)
    (inv : -a.val∈T) (clear : ∀ y : T,∃ m : ℕ,y.val+m • a.val∈Q) :
    letI := (characterInclusion h).toAlgebra
    letI := (characterInclusion (h.trans g)).toAlgebra
    IsLocalizedModule.Away (AddMonoidAlgebra.single a (1:ℂ)) (refineAlgebra h g).toLinearMap := by
  let A := AddMonoidAlgebra ℂ P
  let B := AddMonoidAlgebra ℂ Q
  let C := AddMonoidAlgebra ℂ T
  letI : Algebra A B := (characterInclusion h).toAlgebra
  letI : Algebra A C := (characterInclusion (h.trans g)).toAlgebra
  letI : Algebra B C := (characterInclusion g).toAlgebra
  letI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq (fun r => (characterInclusion_comp h g r).symm)
  let u : A := AddMonoidAlgebra.single a 1
  letI : IsLocalization.Away (algebraMap A B u) C := by
    change IsLocalization.Away (characterInclusion h (AddMonoidAlgebra.single a 1)) _
    rw [show characterInclusion h (AddMonoidAlgebra.single a 1) =
      AddMonoidAlgebra.single (AddSubmonoid.inclusion h a) 1 from by simp [characterInclusion]]
    exact character_localization g _ inv clear
  exact IsLocalizedModule.restrictScalars_powers u (Algebra.linearMap B C)

variable {n : ℕ}

def overlapCell (n : ℕ) : Fin n → Option Bool := fun _ => none

theorem toOverlap {c : Fin n → Option Bool} : cellSemigroup c≤cellSemigroup (overlapCell n) :=
  fun _ _ _ => by simp [overlapCell]

theorem secondary_localization (b : Bool) (c : Fin n → Option Bool) :
    let h := refines_inclusion (principal_refines b c)
    let g := toOverlap (c:=principalCell b c)
    letI := (characterInclusion h).toAlgebra
    letI := (characterInclusion (h.trans g)).toAlgebra
    IsLocalizedModule.Away (AddMonoidAlgebra.single (cellDenominator (!b) c) (1:ℂ)) (refineAlgebra h g).toLinearMap := by
  apply refine_localized
  · intro i
    simp [overlapCell]
  · intro x
    let m := Finset.univ.sup (fun i : Fin n => (x.val i).natAbs)
    refine ⟨m,fun i => ?_⟩
    have bound := Finset.le_sup (f:=fun j : Fin n => (x.val j).natAbs) (Finset.mem_univ i)
    change (x.val i).natAbs≤m at bound
    cases h : c i with
    | none => simp [principalCell,h]
    | some a =>
      cases b <;> cases a <;> simp [principalCell,h,cellDenominator,principalCharacter] <;> omega

end Baxter.XYZ.Cech
