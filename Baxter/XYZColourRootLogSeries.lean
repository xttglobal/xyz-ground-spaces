/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootProduct
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! The regularized logarithm of the modulus appearing in the
finite honeycomb eigenvalue. Its coefficients are empirical root moments. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real

theorem circle_norm (t : ℝ) : ‖circleValue t‖=1 := by
  simp [circleValue,Complex.norm_exp,Complex.mul_re]

theorem circle_power_re (t : ℝ) (j : ℕ) :
    (circleValue t^j).re=cos (2*(j:ℝ)*t) := by
  rw [circleValue,←Complex.exp_nat_mul]
  norm_num [Complex.exp_re,Complex.mul_re,Complex.mul_im]
  congr 1; ring

theorem log_factor_series {s : ℝ} (hs : 0≤s) (h1 : s<1) (t : ℝ) :
    HasSum (fun j : ℕ => s^(j+1)*cos (2*((j:ℝ)+1)*t)/((j:ℝ)+1))
      (-log ‖1-(s:ℂ)*circleValue t‖) := by
  let v : ℂ := (s:ℂ)*circleValue t
  have hv : ‖v‖<1 := by simpa [v,norm_mul,circle_norm,Complex.norm_real,Real.norm_of_nonneg hs] using h1
  have H := (Complex.hasSum_taylorSeries_neg_log hv).map Complex.reCLM Complex.reCLM.continuous
  have entry (j : ℕ) : (v^j/(j:ℂ)).re=s^j*cos (2*(j:ℝ)*t)/j := by
    change (v^j/((j:ℝ):ℂ)).re=_
    dsimp only [v]
    rw [Complex.div_ofReal_re,mul_pow,←Complex.ofReal_pow,Complex.re_ofReal_mul,circle_power_re]
  have S : HasSum (fun j : ℕ => s^j*cos (2*(j:ℝ)*t)/j) (-log ‖1-v‖) := by
    simpa only [Function.comp_def,Complex.reCLM_apply,
      Complex.neg_re,Complex.log_re,entry] using H
  have shift := (hasSum_nat_add_iff' 1).mpr S
  simpa [v] using shift

def realMoment {m : ℕ} (N : ℝ) (v : Fin m → ℝ) (k : ℕ) := (∑ i,cos (2*(k:ℝ)*v i))/N

theorem empirical_log_factor {m : ℕ} (N : ℝ) (v : Fin m → ℝ) {s : ℝ} (hs : 0≤s) (h1 : s<1) :
    HasSum (fun j : ℕ => s^(j+1)/((j:ℝ)+1)*realMoment N v (j+1))
      ((∑ i,-log ‖1-(s:ℂ)*circleValue (v i)‖)/N) := by
  have H := (hasSum_sum (s:=Finset.univ) (fun i _ => log_factor_series hs h1 (v i))).div_const N
  convert! H using 1
  funext j
  simp only [realMoment,Nat.cast_add,Nat.cast_one,div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem circle_power_im (t : ℝ) (j : ℕ) :
    (circleValue t^j).im=sin (2*(j:ℝ)*t) := by
  rw [circleValue,←Complex.exp_nat_mul]
  norm_num [Complex.exp_im,Complex.mul_re,Complex.mul_im]
  congr 1; ring

theorem phaseCorrection_log_abs {r : ℝ} (h1 : |r|<1) (t : ℝ) :
    phaseCorrection r t= -(Complex.log (1-(r:ℂ)*circleValue t)).im := by
  let v : ℂ := (r:ℂ)*circleValue t
  have hv : ‖v‖<1 := by simpa [v,norm_mul,circle_norm,Complex.norm_real,Real.norm_eq_abs] using h1
  have H := (Complex.hasSum_taylorSeries_neg_log hv).map Complex.imCLM Complex.imCLM.continuous
  have entry (j : ℕ) : (v^j/(j:ℂ)).im=r^j*sin (2*(j:ℝ)*t)/j := by
    change (v^j/((j:ℝ):ℂ)).im=_
    dsimp only [v]
    rw [Complex.div_ofReal_im,mul_pow,←Complex.ofReal_pow,Complex.im_ofReal_mul,circle_power_im]
  have S : HasSum (fun j : ℕ => r^j*sin (2*(j:ℝ)*t)/j) (-(Complex.log (1-v)).im) := by
    simpa only [Function.comp_def,Complex.imCLM_apply,
      Complex.neg_im,entry] using H
  have shift := (hasSum_nat_add_iff' 1).mpr S
  rw [phaseCorrection]
  convert! shift.tsum_eq using 1
  · congr 1; funext j
    simp only [phaseTerm,Nat.cast_add,Nat.cast_one]
    ring
  · simp [v]

theorem phaseCorrection_log {r : ℝ} (hr : 0≤r) (h1 : r<1) (t : ℝ) :
    phaseCorrection r t= -(Complex.log (1-(r:ℂ)*circleValue t)).im :=
  phaseCorrection_log_abs (by simpa only [abs_of_nonneg hr] using h1) t

theorem rootPhase_scattering {r : ℝ} (hr : 0≤r) (h1 : r<1) (t : ℝ) :
    Complex.exp ((rootPhase r t:ℂ)*Complex.I)=(circleValue t-(r:ℂ))/(1-(r:ℂ)*circleValue t) := by
  let Z := circleValue t
  let L := Complex.log (1-(r:ℂ)*Z)
  have nz : 1-(r:ℂ)*Z≠0 := by
    apply sub_ne_zero.mpr
    intro h
    have x := congrArg norm h
    simp only [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr,Z,circle_norm,mul_one] at x
    linarith
  have expL : Complex.exp L=1-(r:ℂ)*Z := Complex.exp_log nz
  have arg : (rootPhase r t:ℂ)*Complex.I = 2*(t:ℂ)*Complex.I + (starRingEnd ℂ L-L) := by
    unfold rootPhase
    rw [phaseCorrection_log hr h1,show starRingEnd ℂ L-L= -(L-starRingEnd ℂ L) by ring,Complex.sub_conj]
    push_cast; dsimp only [L,Z]; ring
  have one : Z*starRingEnd ℂ Z=1 := by
    dsimp only [Z]; rw [Complex.mul_conj,←Complex.sq_norm,circle_norm]; norm_num
  rw [arg,Complex.exp_add,Complex.exp_sub,Complex.exp_conj,expL]
  change Z*(starRingEnd ℂ (1-(r:ℂ)*Z)/(1-(r:ℂ)*Z))=(Z-r)/(1-(r:ℂ)*Z)
  rw [←mul_div_assoc,map_sub,map_one,map_mul,Complex.conj_ofReal]
  congr 1
  linear_combination -(r:ℂ)*one

end Baxter.XYZ.Honeycomb.Bethe
