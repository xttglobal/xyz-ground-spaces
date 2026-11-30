/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The Fourier multiplier of the shifted scattering kernel
under integration over one period in real rapidity coordinates. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real MeasureTheory Set

def testWave (k : ℤ) (θ x : ℝ) := cos (2*(k:ℝ)*x+θ)

theorem wave_integral (k : ℤ) (θ a : ℝ) :
    (∫ x in a..a+π,testWave k θ x)=if k=0 then π*cos θ else 0 := by
  by_cases hk : k=0
  · subst k; simp [testWave]
  rw [if_neg hk]
  let u (x : ℝ) := sin (2*(k:ℝ)*x+θ)/(2*k)
  have nz : (2:ℝ)*k≠0 := mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hk)
  have der (x : ℝ) : HasDerivAt u (testWave k θ x) x := by
    have h := (((hasDerivAt_id x).const_mul (2*(k:ℝ))).add_const θ).sin.div_const (2*(k:ℝ))
    have e : cos (2*(k:ℝ)*x+θ)*(2*k*1)/(2*k)=testWave k θ x := by
      rw [mul_one,mul_div_cancel_right₀ _ nz]; rfl
    rw [←e]
    exact h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x)
    ((by fun_prop [testWave] : Continuous (testWave k θ)).intervalIntegrable _ _)]
  unfold u
  rw [show 2*(k:ℝ)*(a+π)+θ=2*k*a+θ+(k:ℝ)*(2*π) from by ring,sin_add_int_mul_two_pi,sub_self]

theorem two_waves_integral (k j : ℕ) (θ t a : ℝ) :
    (∫ x in a..a+π,2*(testWave (k+1) θ x*cos (2*((j:ℝ)+1)*(x-t))))=
      if j=k then π*testWave (k+1) θ t else 0 := by
  let U : ℤ := (k:ℤ)+1
  let V : ℤ := (j:ℤ)+1
  have eq (x : ℝ) : 2*(testWave (k+1) θ x*cos (2*((j:ℝ)+1)*(x-t)))=
      testWave (U+V) (θ-2*((j:ℝ)+1)*t) x+testWave (U-V) (θ+2*((j:ℝ)+1)*t) x := by
    unfold testWave U V
    push_cast
    rw [show 2*((k:ℝ)+1+((j:ℝ)+1))*x+(θ-2*((j:ℝ)+1)*t)=
      (2*((k:ℝ)+1)*x+θ)+(2*((j:ℝ)+1)*(x-t)) from by ring,
      show 2*((k:ℝ)+1-((j:ℝ)+1))*x+(θ+2*((j:ℝ)+1)*t)=
      (2*((k:ℝ)+1)*x+θ)-(2*((j:ℝ)+1)*(x-t)) from by ring,cos_add (2*((k:ℝ)+1)*x+θ) _,cos_sub (2*((k:ℝ)+1)*x+θ) _]
    ring
  simp_rw [eq]
  rw [intervalIntegral.integral_add ((by fun_prop [testWave] : Continuous (testWave _ _)).intervalIntegrable _ _)
    ((by fun_prop [testWave] : Continuous (testWave _ _)).intervalIntegrable _ _),wave_integral,wave_integral,
    if_neg (show U+V≠0 by dsimp [U,V]; omega),zero_add]
  by_cases h : j=k
  · subst j
    simp [U,V,testWave,add_comm]
  · simp [h,show U-V≠0 by dsimp [U,V]; omega]

theorem kernel_fourier {r : ℝ} (hr : 0≤r) (h1 : r<1) (k : ℕ) (θ t a : ℝ) :
    (∫ x in a..a+π,testWave (k+1) θ x*phaseKernel r (x-t))=π*r^(k+1)*testWave (k+1) θ t := by
  let W := testWave (k+1) θ
  let F (j : ℕ) (x : ℝ) := r^(j+1)*(2*(W x*cos (2*((j:ℝ)+1)*(x-t))))
  have maj := (summable_geometric_of_lt_one hr h1).mul_right (2*r)
  have bound (j : ℕ) (x : ℝ) : ‖F j x‖≤r^j*(2*r) := by
    rw [Real.norm_eq_abs]
    simp only [F,abs_mul,abs_of_nonneg (pow_nonneg hr _),abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have u : |W x|≤1 := abs_cos_le_one _
    have v := abs_cos_le_one (2*((j:ℝ)+1)*(x-t))
    calc
      _≤r^(j+1)*(2*(1*1)) := by gcongr
      _=_ := by rw [pow_succ]; ring
  have H := intervalIntegral.hasSum_integral_of_dominated_convergence (a:=a) (b:=a+π) (μ:=volume)
    (fun j (_:ℝ) => r^j*(2*r)) (F:=F)
    (fun j => (by dsimp only [F,W]; fun_prop [testWave] : Continuous (F j)).aestronglyMeasurable)
    (fun j => Filter.Eventually.of_forall (fun x _ => bound j x))
    (Filter.Eventually.of_forall (fun _ _ => maj)) (intervalIntegrable_const)
    (Filter.Eventually.of_forall (fun x _ => (Summable.of_norm_bounded maj (fun j => bound j x)).hasSum))
  have wi : ∫ x in a..a+π,W x=0 := by dsimp only [W]; rw [wave_integral,if_neg (by omega)]
  have ce : Continuous (fun x => ∑' j,F j x) := continuous_tsum (fun j => by dsimp only [F,W]; fun_prop [testWave]) maj bound
  have eq (x : ℝ) : W x*phaseKernel r (x-t)=W x+∑' j,F j x := by
    unfold phaseKernel
    simp_rw [F,show ∀ b c : ℝ,b*(2*(W x*c))=(2*W x)*(b*c) from fun _ _ => by ring]
    rw [tsum_mul_left]; ring
  change (∫ x in a..a+π,W x*phaseKernel r (x-t))=_
  simp_rw [eq]
  rw [intervalIntegral.integral_add ((by dsimp only [W]; fun_prop [testWave] : Continuous W).intervalIntegrable _ _)
    (ce.intervalIntegrable _ _),wi,zero_add,←H.tsum_eq]
  have entry (j : ℕ) : (∫ x in a..a+π,F j x)=
      if j=k then r^(j+1)*(π*testWave (k+1) θ t) else 0 := by
    unfold F W
    rw [intervalIntegral.integral_const_mul,two_waves_integral]
    split <;> simp
  simp only [entry,tsum_ite_eq]
  ring

end Baxter.XYZ.Honeycomb.Bethe
