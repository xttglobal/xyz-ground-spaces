/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCollisionGerm
import Baxter.XYZKagomeNormalizationArc
import Mathlib.RingTheory.PowerSeries.Substitution

/-! The phase curve represents the formal disc at a repeated point,
on all complex local test algebras with nilpotent residue kernel. -/
noncomputable section
open PowerSeries
namespace Baxter.XYZ.Collision

variable {R : Type*} [CommRing R] [Algebra ℂ R]

def discEval {d : R} (hd : IsNilpotent d) : Disc →+* R :=
  (PowerSeries.constantCoeff (R:=R)).comp
    (PowerSeries.substAlgHom (R:=ℂ) (a:=PowerSeries.C (R:=R) d)
      (by change IsNilpotent (PowerSeries.constantCoeff (PowerSeries.C d)); rwa [PowerSeries.constantCoeff_C])).toRingHom

theorem discEval_X {d : R} (hd : IsNilpotent d) : discEval hd X = d := by
  simp [discEval,PowerSeries.substAlgHom_X]

theorem discEval_C {d : R} (hd : IsNilpotent d) (a : ℂ) :
    discEval hd (C a) = algebraMap ℂ R a := by
  unfold discEval
  rw [RingHom.comp_apply]
  change PowerSeries.constantCoeff
    (PowerSeries.substAlgHom _ (algebraMap ℂ Disc a)) = _
  rw [AlgHom.commutes]
  rfl

theorem discEval_residue {d : R} (hd : IsNilpotent d)
    (φ : R →ₐ[ℂ] ℂ) (hφ : φ d = 0) (F : Disc) : φ (discEval hd F) = constantCoeff F := by
  conv_lhs => rw [F.eq_X_mul_shift_add_const]
  simp [discEval_X,discEval_C,hφ]

def PhaseGerm (φ : R →ₐ[ℂ] ℂ) (z A B : ℂ) :=
  {f : AffineFace (algebraMap ℂ R z) // φ f.b=B ∧ φ f.u=A ∧ φ f.v=A}

private def evalArc {z A : ℂ} (p : Arc z A) {d : R} (hd : IsNilpotent d) :
    AffineFace (algebraMap ℂ R z) where
  b := discEval hd p.singleton
  u := discEval hd (p.center+X)
  v := discEval hd (p.center-X)
  F := by simpa only [map_add,map_mul,discEval_C,map_zero] using congrArg (discEval hd) p.first
  G := by simpa only [map_add,map_mul,discEval_C,map_zero] using congrArg (discEval hd) p.second

private theorem evalArc_gap {z A : ℂ} (p : Arc z A) {d : R} (hd : IsNilpotent d) :
    (evalArc p hd).gap = 2*d := by
  simp [evalArc,AffineFace.gap,discEval_X]
  ring

private theorem two_mul_half : (2:R)*algebraMap ℂ R (1/2) = 1 := by
  simpa only [map_mul,map_ofNat,map_one] using congrArg (algebraMap ℂ R) (show (2:ℂ)*(1/2)=1 by norm_num)

/-- The physical formal arc gives every local nilpotent deformation exactly
once, indexed by half the difference of the two repeated slopes. -/
def phaseGermEquiv (φ : R →ₐ[ℂ] ℂ) (units : ∀ t : R, φ t ≠ 0 → IsUnit t)
    (nil : ∀ t : R, φ t = 0 → IsNilpotent t) (z : ℝ) (hz : 0<z) (h1 : z<1)
    {A : ℂ} (p : Arc z A) :
    PhaseGerm φ z A (constantCoeff p.singleton) ≃ LinearMap.ker φ.toLinearMap where
  toFun f := ⟨algebraMap ℂ R (1/2) * f.val.gap,by
    change φ (_ * (f.val.u - f.val.v)) = 0
    simp [f.property.2.1,f.property.2.2]⟩
  invFun d := ⟨evalArc p (nil d.val d.property),by
    dsimp [evalArc]
    rw [discEval_residue _ φ d.property,discEval_residue _ φ d.property,discEval_residue _ φ d.property]
    simp [p.center_at_zero]⟩
  left_inv f := by
    let q := algebraMap ℂ R (1/2) * f.val.gap
    have hq : φ q=0 := by simp [q,AffineFace.gap,f.property.2.1,f.property.2.2]
    let g := evalArc p (nil q hq)
    have hgB : φ g.b = constantCoeff p.singleton := discEval_residue _ φ hq _
    have hgu : φ g.u=A := by simp [g,evalArc,discEval_residue _ φ hq,p.center_at_zero]
    have hgv : φ g.v=A := by simp [g,evalArc,discEval_residue _ φ hq,p.center_at_zero]
    have he : g.gap = f.val.gap := by
      rw [show g.gap=2*q from evalArc_gap p _,show q= _ from rfl,←mul_assoc,two_mul_half,one_mul]
    have hz₀ : ((z:ℝ):ℂ) ≠ 0 := by exact_mod_cast hz.ne'
    have hsq : z^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr h1) (by linarith : 0<1+z)]
    have hsame := physical_collision_coordinates φ.toRingHom units
      (z:=algebraMap ℂ R (z:ℂ)) (by simpa using hz₀)
      (by simpa using (show (z:ℂ)^2 ≠ 1 by exact_mod_cast hsq.ne))
      (by simpa using (show (z:ℂ)^2 ≠ 9 by exact_mod_cast (show z^2 ≠ 9 by linarith)))
      g f.val hgB f.property.1 hgu hgv f.property.2.1 f.property.2.2 p.distinct
    have hb := hsame.1.mpr (congrArg (· ^ 2) he)
    have hu := hsame.2.mpr he
    have hv : g.v=f.val.v := by unfold AffineFace.gap at he; linear_combination hu-he
    apply Subtype.ext
    change g = f.val
    exact AffineFace.ext hb hu hv
  right_inv d := by
    apply Subtype.ext
    change algebraMap ℂ R (1/2) * (evalArc p _).gap = d.val
    rw [evalArc_gap,←mul_assoc,mul_comm (algebraMap ℂ R (1/2)) 2,two_mul_half,one_mul]

end Baxter.XYZ.Collision
