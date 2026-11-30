/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootProduct
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Uniform control near the central zero of the nested eigenvalue factor. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real

theorem circle_chord (t : ℝ) : ‖1-circleValue t‖=2*|sin t| := by
  have hn : ‖circleValue t‖=1 := by simp [circleValue,Complex.norm_exp,Complex.mul_re]
  have re : (circleValue t).re=cos (2*t) := by simp [circleValue,Complex.exp_re,Complex.mul_re,Complex.mul_im]
  have S : ‖1-circleValue t‖^2=4*(sin t)^2 := by
    rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,←Complex.sq_norm,hn,
      one_mul,Complex.conj_re,re,Real.cos_two_mul]
    nlinarith [sin_sq_add_cos_sq t]
  have h := sq_abs (sin t)
  nlinarith [norm_nonneg (1-circleValue t),abs_nonneg (sin t)]

theorem log_one_add_sqrt {x : ℝ} (hx : 0≤x) : log (1+x)≤2*√x := by
  have hs : √(1+x)≤1+√x := (sqrt_le_iff.mpr ⟨by positivity,by
    nlinarith [sq_sqrt hx,sqrt_nonneg x]⟩)
  have H := log_le_sub_one_of_pos (sqrt_pos.mpr (by linarith : 0<1+x))
  rw [log_sqrt (by linarith : 0≤1+x)] at H
  linarith

theorem regularized_log_chord {Z : ℂ} (hZ : ‖Z‖=1) (hn : Z≠1) {q : ℝ} (hq : 0<q) (hb : q≤1) :
    |log ‖1-(q:ℂ)*Z‖-log ‖1-Z‖|≤-log q+2*√(1-q)/√‖1-Z‖ := by
  let d := ‖1-Z‖
  let b := ‖1-(q:ℂ)*Z‖
  have dp : 0<d := norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm)
  have sq : b^2=q*d^2+(1-q)^2 := by
    dsimp [b,d]
    simp only [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,
      Complex.normSq_ofReal,←Complex.sq_norm Z,hZ,one_pow,map_mul,Complex.conj_ofReal,one_mul,
      Complex.conj_re,Complex.re_ofReal_mul]
    ring
  have qb : q*d≤b := by
    have p : 0≤q*(1-q)*d^2 := by positivity
    apply (sq_le_sq₀ (mul_nonneg hq.le dp.le) (show 0≤b from norm_nonneg _)).mp
    nlinarith [sq_nonneg (1-q)]
  have bp : 0<b := (mul_pos hq dp).trans_le qb
  have bd : b≤d+(1-q) := by
    have eq : 1-(q:ℂ)*Z=(1-Z)+((1-q:ℝ):ℂ)*Z := by push_cast; ring
    dsimp [b,d]
    rw [eq]
    simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hb),hZ,mul_one]
      using norm_add_le (1-Z) (((1-q:ℝ):ℂ)*Z)
  have upper : log b-log d≤2*√(1-q)/√d := by
    rw [←log_div bp.ne' dp.ne']
    have u : b/d≤1+(1-q)/d := by rw [add_div' _ _ _ dp.ne']; exact (div_le_div_iff_of_pos_right dp).mpr (by linarith)
    apply (log_le_log (div_pos bp dp) u).trans
    rw [mul_div_assoc,←sqrt_div (sub_nonneg.mpr hb)]
    exact log_one_add_sqrt (div_nonneg (sub_nonneg.mpr hb) dp.le)
  have lower := log_le_log (mul_pos hq dp) qb
  rw [log_mul hq.ne' dp.ne'] at lower
  apply abs_le.mpr
  have lq := log_nonpos hq.le hb
  have e : 0≤2*√(1-q)/√d := by positivity
  change _≤log b-log d ∧ log b-log d≤_
  exact ⟨by linarith,by linarith⟩

theorem inverse_sqrt_sum (m : ℕ) :
    (∑ j ∈ Finset.range m,1/√((j:ℝ)+1))≤2*√(m:ℝ) := by
  induction m with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    have h : 0<√((j:ℝ)+1) := by positivity
    have mono : √(j:ℝ)≤√((j:ℝ)+1) := sqrt_le_sqrt (by linarith)
    have D := mul_nonneg (sub_nonneg.mpr mono) (sub_nonneg.mpr mono)
    have add : 1/√((j:ℝ)+1)≤2*(√((j:ℝ)+1)-√(j:ℝ)) := by
      apply (div_le_iff₀ h).mpr
      nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) j),sq_sqrt (show 0≤(j:ℝ)+1 by positivity)]
    linarith

end Baxter.XYZ.Honeycomb.Bethe
