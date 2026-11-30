/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootLogSeries
import Baxter.XYZColourRootEquations

noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real

def scattering (r : ℝ) (Z : ℂ) := (Z-(r:ℂ))/(1-(r:ℂ)*Z)

theorem circle_sub (x y : ℝ) : circleValue (x-y)=circleValue x/circleValue y := by
  unfold circleValue
  rw [←Complex.exp_sub]; congr 1; push_cast; ring

private def ei (t : ℝ) := Complex.exp ((t:ℂ)*Complex.I)

private theorem ei_add (a b : ℝ) : ei (a+b)=ei a*ei b := by simp [ei,add_mul,Complex.exp_add]

private theorem ei_sub (a b : ℝ) : ei (a-b)=ei a/ei b := by simp [ei,sub_mul,Complex.exp_sub]

private theorem ei_nat_mul (k : ℕ) (a : ℝ) : ei ((k:ℝ)*a)=ei a^k := by
  simp [ei,mul_assoc,Complex.exp_nat_mul]

private theorem ei_sum {d : ℕ} (a : Fin d → ℝ) : ei (∑ i,a i)=∏ i,ei (a i) := by
  simp [ei,Finset.sum_mul,Complex.exp_sum]

private theorem ei_label {d : ℕ} (i : Fin d) : ei (indexAngle i)=(-1:ℂ)^(d+1) := by
  have val : ei (indexAngle i)=Complex.exp ((i.val:ℂ)*(2*(π:ℂ)*Complex.I))*
      Complex.exp ((π:ℂ)*Complex.I)*Complex.exp ((d:ℂ)*(-π*Complex.I)) := by
    unfold ei indexAngle
    rw [←Complex.exp_add,←Complex.exp_add]
    congr 1; push_cast; ring
  rw [val,Complex.exp_nat_mul_two_pi_mul_I,Complex.exp_pi_mul_I,Complex.exp_nat_mul,
    neg_mul,Complex.exp_neg_pi_mul_I,pow_succ]; ring

theorem rational_root_equations {m : ℕ} {r : ℝ} (hr : 0≤r) (h1 : r<1) {w : Roots m} (h : RealRootEquations r w) :
    (∀ i,scattering r (circleValue (w.1 i))^(3*m) /
        (∏ j,scattering (r^2) (circleValue (w.1 i)/circleValue (w.1 j)))*
        (∏ j,scattering r (circleValue (w.1 i)/circleValue (w.2 j)))= -1) ∧
    (∀ i,(∏ j,scattering r (circleValue (w.2 i)/circleValue (w.1 j)))/
        (∏ j,scattering (r^2) (circleValue (w.2 i)/circleValue (w.2 j)))=(-1:ℂ)^(m+1)) := by
  have f (x : ℝ) : ei (rootPhase r x)=scattering r (circleValue x) := rootPhase_scattering hr h1 x
  have g (x : ℝ) : ei (rootPhase (r^2) x)=scattering (r^2) (circleValue x) :=
    rootPhase_scattering (sq_nonneg r) (pow_lt_one₀ hr h1 (by decide)) x
  constructor
  · intro i
    have H := congrArg ei (h.1 i)
    rw [ei_label,ei_add,ei_sub,show 3*(m:ℝ)=((3*m:ℕ):ℝ) by push_cast; ring,ei_nat_mul,
      ei_sum,ei_sum] at H
    have sign : (-1:ℂ)^(2*m+1)= -1 := by rw [pow_succ,pow_mul,neg_one_sq,one_pow,one_mul]
    simpa only [f,g,circle_sub,sign] using H
  · intro i
    have H := congrArg ei (h.2 i)
    simpa only [ei_label,ei_sub,ei_sum,f,g,circle_sub] using H

end Baxter.XYZ.Honeycomb.Bethe
