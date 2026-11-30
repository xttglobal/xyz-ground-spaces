/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRapidities
import Baxter.XYZColourRootProductPair
import Baxter.XYZColourBetheScattering

noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe

private theorem away {a : ℝ} (h0 : 0≤a) (h1 : a<1) {Z : ℂ} (hz : ‖Z‖=1) :
    Z-(a:ℂ)≠0 ∧ 1-(a:ℂ)*Z≠0 := by
  constructor <;> intro h
  · have H := congrArg norm (sub_eq_zero.mp h)
    rw [hz,Complex.norm_real,Real.norm_of_nonneg h0] at H
    linarith
  · have H := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one,norm_mul,hz,mul_one,Complex.norm_real,Real.norm_of_nonneg h0] at H
    linarith

theorem scattering_ne_zero {a : ℝ} (h0 : 0≤a) (h1 : a<1) {Z : ℂ} (hz : ‖Z‖=1) :
    scattering a Z≠0 := div_ne_zero (away h0 h1 hz).1 (away h0 h1 hz).2

private theorem ft {s : ℝ} {u v U V : ℂ} (hu : u^6=U) (hv : v^6=V) :
    forwardF (s:ℂ) u v=(V-((s^3:ℝ):ℂ)^2*U)/(((s^3:ℝ):ℂ)*(V-U)) := by
  unfold forwardF; rw [hu,hv]; push_cast; ring

theorem outer_site_ratio {s : ℝ} (hs : 0<s) (h1 : s<1) (t : ℝ) :
    let v := physicalRapidity (s^3) t
    equalWeight (s:ℂ) v/distinctWeight (s:ℂ) v= -scattering (s^3) (circleValue t) := by
  let r := s^3
  have r0 : 0<r := pow_pos hs _
  have r1 : r<1 := pow_lt_one₀ hs.le h1 (by decide)
  have nz : (r:ℂ)≠0 := by exact_mod_cast r0.ne'
  have s3 : (s:ℂ)^3=(r:ℂ) := by dsimp [r]; push_cast; rfl
  have s6 : (s:ℂ)^6=(r:ℂ)^2 := by rw [←s3]; ring
  have az := (away r0.le r1 (circle_norm t)).2
  let Z := circleValue t
  change ((physicalRapidity r t)^6-(s:ℂ)^6)/((s:ℂ)^3*((physicalRapidity r t)^6-1))= -((Z-r)/(1-(r:ℂ)*Z))
  rw [physicalRapidity_six,s6,s3]
  change ((r:ℂ)*Z-(r:ℂ)^2)/((r:ℂ)*((r:ℂ)*Z-1))=_
  have posD : 1-(r:ℂ)*Z≠0 := az
  have negD : (r:ℂ)*Z-1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp posD))
  field_simp [nz,posD,negD]
  ring

theorem outer_vacuum_ratio {s : ℝ} (hs : 0<s) (h1 : s<1) (t : ℝ) :
    backwardF (s:ℂ) s (physicalRapidity (s^3) t)=outerFactor (s^3) t := by
  let r := s^3
  let X := circleValue t
  have hr : 0<r := pow_pos hs _
  have hR : r<1 := pow_lt_one₀ hs.le h1 (by decide)
  have nz : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  have s6 : (s:ℂ)^6=(r:ℂ)^2 := by dsimp [r]; push_cast; ring
  have neq : X-(r:ℂ)≠0 := (away hr.le hR (circle_norm t)).1
  have d : (r:ℂ)^2-r*X≠0 := by
    rw [show (r:ℂ)^2-r*X= -(r*(X-r)) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero nz neq)
  rw [backwardF,ft (physicalRapidity_six r t) s6]
  change ((r:ℂ)^2-r^2*(r*X))/(r*((r:ℂ)^2-r*X))= -((X-r)/(1-r*X))⁻¹
  rw [inv_div]
  field_simp [nz,neq,d,sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp neq))]
  ring

/-- The two surviving nested transfer terms at the honeycomb point. -/
theorem inner_physical_ratios {s : ℝ} (hs : 0<s) (t : ℝ) (hn : circleValue t≠1) :
    let w := physicalRapidity ((s^3)^2) t
    ((s^3:ℝ):ℂ)*forwardF (s:ℂ) s w=rootReverse (s^3) t ∧
    ((s^3:ℝ):ℂ)*backwardF (s:ℂ) s w=rootNumerator (s^3) t := by
  let r := s^3
  let Y := circleValue t
  have nz : (r:ℂ)≠0 := by exact_mod_cast (pow_pos hs 3).ne'
  have s6 : (s:ℂ)^6=(r:ℂ)^2 := by dsimp [r]; push_cast; ring
  have Y1 : Y-1≠0 := sub_ne_zero.mpr hn
  have w6 : (physicalRapidity (r^2) t)^6=(r:ℂ)^2*Y := by rw [physicalRapidity_six]; push_cast; rfl
  have d : (r:ℂ)^2*Y-r^2≠0 := by
    rw [show (r:ℂ)^2*Y-r^2=r^2*(Y-1) by ring]; exact mul_ne_zero (pow_ne_zero _ nz) Y1
  dsimp only
  constructor
  · rw [ft s6 w6]
    change (r:ℂ)*((r^2*Y-r^2*r^2)/(r*(r^2*Y-r^2)))=(Y-r^2)/(Y-1)
    field_simp [nz,d,Y1]
  · rw [backwardF,ft w6 s6]
    change (r:ℂ)*((r^2-r^2*(r^2*Y))/(r*(r^2-r^2*Y)))=(1-r^2*Y)/(1-Y)
    field_simp [nz,sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp d)),sub_ne_zero.mpr hn.symm]

end Baxter.XYZ.Honeycomb.Bethe

