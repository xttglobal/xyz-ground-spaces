/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! Error of finite equal-mass quantile cells. It depends only on their
total length and the variation of the test function. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real MeasureTheory Finset Set

theorem quantile_cell_error {a b c D : ℝ} (hc : c∈Icc a b) (hD : 0≤D)
    (g f : ℝ → ℝ) (hg : Continuous g) (hf : Continuous f) (non : ∀ x∈Icc a b,0≤g x)
    (lip : ∀ x∈Icc a b,|f x-f c|≤D*|x-c|) :
    |(∫ x in a..b,f x*g x)-f c*(∫ x in a..b,g x)|≤D*(b-a)*(∫ x in a..b,g x) := by
  have hab := hc.1.trans hc.2
  let F := fun x => (f x-f c)*g x
  have cf : Continuous F := (hf.sub continuous_const).mul hg
  have eq : (∫ x in a..b,f x*g x)-f c*(∫ x in a..b,g x)=∫ x in a..b,F x := by
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_sub (f:=fun x => f x*g x) (g:=fun x => f c*g x) (μ:=volume)
      ((hf.mul hg).intervalIntegrable _ _) ((continuous_const.mul hg).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro x _; dsimp only [F]; ring
  rw [eq,←intervalIntegral.integral_const_mul]
  apply (intervalIntegral.abs_integral_le_integral_abs hab).trans
  apply intervalIntegral.integral_mono_on hab (cf.abs.intervalIntegrable _ _) ((continuous_const.mul hg).intervalIntegrable _ _)
  intro x hx
  have hx' : |x-c|≤b-a := abs_le.mpr ⟨by linarith [hx.1,hc.2],by linarith [hx.2,hc.1]⟩
  dsimp only [F]
  rw [abs_mul,abs_of_nonneg (non x hx)]
  exact mul_le_mul_of_nonneg_right ((lip x hx).trans (mul_le_mul_of_nonneg_left hx' hD)) (non x hx)

theorem quantile_error (n : ℕ) (b c : ℕ → ℝ) (w D : ℝ) (hD : 0≤D)
    (g f : ℝ → ℝ) (hg : Continuous g) (hf : Continuous f)
    (nodes : ∀ i<n,c i∈Icc (b i) (b (i+1))) (mass : ∀ i<n,(∫ x in (b i)..(b (i+1)),g x)=w)
    (non : ∀ i<n,∀ x∈Icc (b i) (b (i+1)),0≤g x)
    (lip : ∀ i<n,∀ x∈Icc (b i) (b (i+1)),|f x-f (c i)|≤D*|x-c i|) :
    |(∫ x in (b 0)..(b n),f x*g x)-w*(∑ i∈range n,f (c i))|≤D*w*(b n-b 0) := by
  rw [←intervalIntegral.sum_integral_adjacent_intervals (f:=fun x => f x*g x) (μ:=volume) (a:=b) (n:=n)
    (fun _ _ => (hf.mul hg).intervalIntegrable _ _),mul_comm w,Finset.sum_mul,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _≤∑ i∈range n,D*w*(b (i+1)-b i) := by
      apply sum_le_sum
      intro i hi
      have ind := mem_range.mp hi
      have H := quantile_cell_error (nodes i ind) hD g f hg hf (non i ind) (lip i ind)
      rw [mass i ind] at H
      exact H.trans_eq (by ring)
    _=D*w*(b n-b 0) := by rw [←Finset.mul_sum,Finset.sum_range_sub]

end Baxter.XYZ.Honeycomb.Bethe
