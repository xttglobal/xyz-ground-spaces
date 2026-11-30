/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootCountingFunctions

noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real

theorem kernel_deviation {r R : ℝ} (hr : 0≤r) (hb : r≤R) (hR : R<1) (t : ℝ) :
    |phaseKernel r t-1|≤2*R/(1-R) := by
  have sum := (hasSum_geometric_of_lt_one (hr.trans hb) hR).mul_right R
  have bound (j : ℕ) : ‖r^(j+1)*cos (2*((j:ℝ)+1)*t)‖≤R^j*R := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hr _)]
    calc
      _≤r^(j+1)*1 := mul_le_mul_of_nonneg_left (abs_cos_le_one _) (pow_nonneg hr _)
      _≤R^j*R := by rw [mul_one,←pow_succ]; gcongr
  have H := tsum_of_norm_bounded sum bound
  rw [Real.norm_eq_abs] at H
  unfold phaseKernel
  rw [add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _≤2*((1-R)⁻¹*R) := mul_le_mul_of_nonneg_left H (by norm_num)
    _=2*R/(1-R) := by ring

private theorem sum_deviation {d : ℕ} (q : Fin d → ℝ) {r R : ℝ}
    (hr : 0≤r) (hb : r≤R) (hR : R<1) (t : ℝ) :
    |(∑ j,phaseKernel r (t-q j))-(d:ℝ)|≤(d:ℝ)*(2*R/(1-R)) := by
  have h := Finset.abs_sum_le_sum_abs (fun i : Fin d => phaseKernel r (t-q i)-1) Finset.univ
  rw [Finset.sum_sub_distrib] at h
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  apply h.trans
  calc
    _≤∑ _i : Fin d,2*R/(1-R) := Finset.sum_le_sum (fun _ _ => kernel_deviation hr hb hR _)
    _=_ := by simp

theorem counting_derivative_bounds {m : ℕ} (hm : 0<m) {r R : ℝ} (hr : 0≤r) (hb : r≤R) (hR : R<1)
    (w : Roots m) (t : ℝ) :
    |derivativeFirst r w t-2/3|≤2*(2*R/(1-R)) ∧ |derivativeSecond r w t-1/3|≤2*R/(1-R) := by
  have mpos : 0<(m:ℝ) := by exact_mod_cast hm
  have H := kernel_deviation hr hb hR t
  have sq : r^2≤R := (pow_le_of_le_one hr ((hb.trans_lt hR).le) (by decide : (2:ℕ)≠0)).trans hb
  have bound {d : ℕ} (q : Fin d → ℝ) {s : ℝ} (hs : 0≤s) (hsR : s≤R) :
      |(∑ i,phaseKernel s (t-q i))/(3*m)-(d:ℝ)/(3*m)|≤(d:ℝ)*(2*R/(1-R))/(3*m) := by
    rw [←sub_div,abs_div,abs_of_pos (by positivity : 0<3*(m:ℝ))]
    exact div_le_div_of_nonneg_right (sum_deviation q hs hsR hR t) (by positivity)
  have A := bound w.1 (sq_nonneg r) sq
  have B := bound w.2 hr hb
  have C := bound w.1 hr hb
  have D := bound w.2 (sq_nonneg r) sq
  rw [abs_le] at A B C D H
  simp only [Nat.cast_mul,Nat.cast_ofNat] at A C
  unfold derivativeFirst derivativeSecond
  have nz := mpos.ne'
  have a (x : ℝ) : 2*(m:ℝ)*x/(3*m)=2/3*x := by field_simp [nz]
  have b (x : ℝ) : (m:ℝ)*x/(3*m)=1/3*x := by field_simp [nz]
  rw [a,show 2*(m:ℝ)/(3*m)=2/3 by field_simp [nz]] at A C
  rw [b,show (m:ℝ)/(3*m)=1/3 by field_simp [nz]] at B D
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

theorem small_counting_positive {m : ℕ} (hm : 0<m) {r : ℝ} (hr : 0≤r) (hb : r≤1/17)
    (w : Roots m) (t : ℝ) : 0<derivativeFirst r w t ∧ 0<derivativeSecond r w t := by
  have ⟨a,b⟩ := counting_derivative_bounds hm hr hb (by norm_num) w t
  norm_num at a b
  exact ⟨by linarith [(abs_le.mp a).1],by linarith [(abs_le.mp b).1]⟩

end Baxter.XYZ.Honeycomb.Bethe
