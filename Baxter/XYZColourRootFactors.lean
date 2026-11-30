/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourPhysicalRatios

noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe

/-- Scattering in terms of two spectral-circle coordinates. -/
theorem scattering_pair (r : ℝ) (X Y : ℂ) (hy : Y≠0) :
    scattering r (X/Y)=(X-r*Y)/(Y-r*X) := by
  unfold scattering
  rw [show X/Y-(r:ℂ)=(X-r*Y)/Y by field_simp,show 1-(r:ℂ)*(X/Y)=(Y-r*X)/Y by field_simp]
  exact div_div_div_cancel_right₀ hy _ _

private def fracF (r U V : ℂ) := (V-r^2*U)/(r*(V-U))

private theorem frac_scale {r U V h : ℂ} (hn : h≠0) : fracF r (h*U) (h*V)=fracF r U V := by
  unfold fracF
  rw [show h*V-r^2*(h*U)=h*(V-r^2*U) by ring,show r*(h*V-h*U)=h*(r*(V-U)) by ring,
    mul_div_mul_left _ _ hn]

private theorem same_frac {s : ℝ} {ρ : ℝ} (hρ : 0<ρ) (x y : ℝ) :
    forwardF (s:ℂ) (physicalRapidity ρ x) (physicalRapidity ρ y)=fracF ((s^3:ℝ):ℂ) (circleValue x) (circleValue y) := by
  have hf : forwardF (s:ℂ) (physicalRapidity ρ x) (physicalRapidity ρ y)=
      fracF ((s^3:ℝ):ℂ) ((ρ:ℂ)*circleValue x) ((ρ:ℂ)*circleValue y) := by
    unfold forwardF fracF
    rw [physicalRapidity_six,physicalRapidity_six,Complex.ofReal_pow]
    rw [show (s:ℂ)^6=((s:ℂ)^3)^2 by ring]
  exact hf.trans (frac_scale (by exact_mod_cast hρ.ne'))

private theorem same_ratio_algebra {r X Y : ℂ} (nm : X-r^2*Y≠0) :
    (Y-r^2*X)/(r*(Y-X))=(X-r^2*Y)/(r*(X-Y))*(-((Y-r^2*X)/(X-r^2*Y))) := by
  let a := X-r^2*Y
  let b := Y-r^2*X
  let d := r*(X-Y)
  change b/(r*(Y-X))=a/d*(-(b/a))
  rw [show r*(Y-X)= -d by dsimp [d]; ring,div_neg,mul_neg,neg_inj,div_mul_div_comm,
    mul_comm a b,mul_div_mul_right _ _ nm]

theorem scattering_same_level {s ρ : ℝ} (hs : 0<s) (h1 : s<1) (hρ : 0<ρ) (x y : ℝ)
    (_hne : circleValue x≠circleValue y) :
    forwardF (s:ℂ) (physicalRapidity ρ x) (physicalRapidity ρ y)=
      backwardF (s:ℂ) (physicalRapidity ρ x) (physicalRapidity ρ y)*
        (-(scattering ((s^3)^2) (circleValue x/circleValue y))⁻¹) := by
  let r := s^3
  let X := circleValue x
  let Y := circleValue y
  have r0 : 0<r := pow_pos hs _
  have r1 : r<1 := pow_lt_one₀ hs.le h1 (by decide)
  have rs : r^2<1 := pow_lt_one₀ r0.le r1 (by decide)
  have nm : X-(r:ℂ)^2*Y≠0 := by
    intro h
    have e := congrArg norm (sub_eq_zero.mp h)
    rw [show ‖X‖=1 from circle_norm x,norm_mul,show ‖Y‖=1 from circle_norm y,norm_pow,
      Complex.norm_real,Real.norm_of_nonneg r0.le,mul_one] at e
    linarith
  rw [backwardF,same_frac hρ,same_frac hρ,scattering_pair _ (circleValue x) (circleValue y) (Complex.exp_ne_zero _),inv_div]
  change (Y-(r:ℂ)^2*X)/(r*(Y-X))=(X-r^2*Y)/(r*(X-Y))*(-((Y-((r^2:ℝ):ℂ)*X)/(X-((r^2:ℝ):ℂ)*Y)))
  simpa only [X,Y,r,Complex.ofReal_pow] using same_ratio_algebra nm

theorem scattering_cross_level {s : ℝ} (hs : 0<s) (h1 : s<1) (x y : ℝ) :
    let r := s^3
    let a := forwardF (s:ℂ) (physicalRapidity r x) (physicalRapidity (r^2) y)
    a= -(scattering r (circleValue x/circleValue y))⁻¹ ∧ a= -scattering r (circleValue y/circleValue x) := by
  let r := s^3
  let X := circleValue x
  let Y := circleValue y
  have r0 : 0<r := pow_pos hs _
  have r1 : r<1 := pow_lt_one₀ hs.le h1 (by decide)
  have rn : (r:ℂ)≠0 := by exact_mod_cast r0.ne'
  have nm : X-(r:ℂ)*Y≠0 := by
    intro h
    have e := congrArg norm (sub_eq_zero.mp h)
    rw [show ‖X‖=1 from circle_norm x,norm_mul,show ‖Y‖=1 from circle_norm y,Complex.norm_real,
      Real.norm_of_nonneg r0.le,mul_one] at e
    linarith
  have F : forwardF (s:ℂ) (physicalRapidity r x) (physicalRapidity (r^2) y)=fracF (r:ℂ) X (r*Y) := by
    rw [←frac_scale (r:=(r:ℂ)) (U:=X) (V:=(r:ℂ)*Y) (h:=(r:ℂ)) rn]
    unfold forwardF fracF
    rw [physicalRapidity_six,physicalRapidity_six,show (s:ℂ)^6=(r:ℂ)^2 by dsimp [r]; push_cast; ring]
    push_cast
    simp only [X,Y,r,Complex.ofReal_pow]
    ring
  dsimp only
  rw [F,scattering_pair _ (circleValue x) (circleValue y) (Complex.exp_ne_zero _),scattering_pair _ (circleValue y) (circleValue x) (Complex.exp_ne_zero _),inv_div]
  change (r*Y-(r:ℂ)^2*X)/(r*(r*Y-X))= -((Y-r*X)/(X-r*Y)) ∧
    (r*Y-(r:ℂ)^2*X)/(r*(r*Y-X))= -((Y-r*X)/(X-r*Y))
  constructor <;> field_simp [rn,nm,sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp nm))] <;> ring

end Baxter.XYZ.Honeycomb.Bethe

