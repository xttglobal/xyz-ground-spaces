/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootDiscrepancy
import Baxter.XYZColourRootConvolution
import Baxter.XYZColourRootUniform
import Baxter.XYZColourRootKernelBounds

/-! Quantitative a posteriori stability of the empirical counting
functions throughout the open region of strictly increasing counts. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real

def frequencyAngle (j : ℕ) (t : ℝ) := -2*((j:ℝ)+1)*t

theorem count_kernel_series {m : ℕ} (hm : 0<m) {r : ℝ} (hr : 0≤r) (h1 : r<1) (w : Roots m) (t : ℝ) :
    let a := fun j : ℕ => r^(j+1)
    let U := fun j => moment (3*m) w.1 j (frequencyAngle j t)
    let V := fun j => moment (3*m) w.2 j (frequencyAngle j t)
    let C := fun j : ℕ => cos (2*((j:ℝ)+1)*t)
    HasSum (fun j => 2*(a j*C j-(a j)^2*U j+a j*V j)) (derivativeFirst r w t-2/3) ∧
      HasSum (fun j => 2*(a j*U j-(a j)^2*V j)) (derivativeSecond r w t-1/3) := by
  dsimp only
  have mp : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  have row {d : ℕ} {s : ℝ} (hs : 0≤s) (hs1 : s<1) (q : Fin d → ℝ) :
      HasSum (fun j => 2*s^(j+1)*moment (3*m) q j (frequencyAngle j t))
        ((∑ i,phaseKernel s (t-q i))/(3*m)-(d:ℝ)/(3*m)) := by
    simpa [moment,frequencyAngle,signedMoment,kernelRow] using kernelRow_expansion (3*(m:ℝ)) hs hs1 q (fun _ => 1) t
  have K : HasSum (fun j : ℕ => 2*(r^(j+1)*cos (2*((j:ℝ)+1)*t))) (phaseKernel r t-1) := by
    unfold phaseKernel
    rw [add_sub_cancel_left]
    apply HasSum.mul_left
    apply Summable.hasSum
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hr h1).mul_right r)
    intro j
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hr _),←pow_succ]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_cos_le_one (2*((j:ℝ)+1)*t)) (pow_nonneg hr (j+1))
  have sq := pow_lt_one₀ hr h1 (by decide : 2≠0)
  have P := (K.sub (row (sq_nonneg r) sq w.1)).add (row hr h1 w.2)
  have Q := (row hr h1 w.1).sub (row (sq_nonneg r) sq w.2)
  constructor
  · convert! P using 1
    · funext j; rw [pow_right_comm r 2 (j+1)]; ring
    · unfold derivativeFirst; push_cast; field_simp [mp]; ring
  · convert! Q using 1
    · funext j; rw [pow_right_comm r 2 (j+1)]; ring
    · unfold derivativeSecond; push_cast; field_simp [mp]; ring

theorem exact_density_series (b : Bool) {r : ℝ} (hr : 0≤r) (h1 : r<1) (t : ℝ) :
    HasSum (fun j : ℕ => 2*((if b then secondMode (r^(j+1)) else firstMode (r^(j+1)))*cos (2*((j:ℝ)+1)*t)))
      (density b r t-(if b then (1/3:ℝ) else 2/3)) := by
  have S : Summable (fun j : ℕ => (if b then secondMode (r^(j+1)) else firstMode (r^(j+1)))*cos (2*((j:ℝ)+1)*t)) := by
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hr h1).mul_right r)
    intro j
    obtain ⟨f,fu,s,su⟩ := mode_bounds (pow_nonneg hr (j+1))
    have e := su.trans (pow_le_of_le_one (pow_nonneg hr _) (pow_le_one₀ hr h1.le) (by norm_num : 2≠0))
    rw [Real.norm_eq_abs,abs_mul,←pow_succ]
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true,abs_of_nonneg f,abs_of_nonneg s]
    · simpa only [mul_one] using mul_le_mul fu (abs_cos_le_one (2*((j:ℝ)+1)*t)) (abs_nonneg _) (pow_nonneg hr _)
    · simpa only [mul_one] using mul_le_mul e (abs_cos_le_one (2*((j:ℝ)+1)*t)) (abs_nonneg _) (pow_nonneg hr _)
  have H := S.hasSum.mul_left 2
  cases b <;> simpa [density,cosineDensity,mode_masses.1,mode_masses.2] using H

theorem derivative_density_error {m : ℕ} (hm : 0<m) {r R : ℝ} (hr : 0≤r) (hb : r≤R) (hR : R<1)
    {w : Roots m} (symm : reflectRoots w=w) (eqs : RealRootEquations r w)
    (pos : ∀ t,0<derivativeFirst r w t ∧ 0<derivativeSecond r w t) (t : ℝ) :
    |derivativeFirst r w t-density false r t|≤(32*π*R/(1-R)^2)/(9*m) ∧
      |derivativeSecond r w t-density true r t|≤(32*π*R/(1-R)^2)/(9*m) := by
  have hp := hb.trans_lt hR
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  let A (j : ℕ) := r^(j+1)
  let C (j : ℕ) := cos (2*((j:ℝ)+1)*t)
  let U j := moment (3*m) w.1 j (frequencyAngle j t)-firstMode (A j)*C j
  let V j := moment (3*m) w.2 j (frequencyAngle j t)-secondMode (A j)*C j
  let E (j : ℕ) := (4/3)*(2*((j:ℝ)+1)*π/(3*m))
  have bounds (j : ℕ) : |U j|≤E j ∧ |V j|≤E j := by
    simpa only [U,V,E,A,C,frequencyAngle,neg_mul,cos_neg] using finite_mode_discrepancy hm hr hp symm eqs pos j (frequencyAngle j t)
  have major := (linear_geometric (hr.trans hb) hR).mul_right (32*π*R/(9*m))
  have bound (j : ℕ) (u v : ℝ) (hu : |u|≤E j) (hv : |v|≤E j) :
      ‖2*(A j*v-(A j)^2*u)‖≤(((j:ℝ)+1)*R^j)*(32*π*R/(9*m)) := by
    have a : 0≤A j := pow_nonneg hr _
    have aa := pow_le_of_le_one a (pow_le_one₀ hr hp.le) (by norm_num : 2≠0)
    have ar : A j≤R^(j+1) := pow_le_pow_left₀ hr hb _
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply (mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num : (0:ℝ)≤2)).trans
    simp only [abs_mul,abs_of_nonneg a,abs_of_nonneg (sq_nonneg (A j))]
    calc
      _≤2*(R^(j+1)*E j+R^(j+1)*E j) := mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul ar hv (abs_nonneg _) (pow_nonneg (hr.trans hb) _))
        (mul_le_mul (aa.trans ar) hu (abs_nonneg _) (pow_nonneg (hr.trans hb) _))) (by norm_num)
      _=_ := by dsimp [E]; rw [pow_succ]; ring
  obtain ⟨f,g⟩ := count_kernel_series hm hr hp w t
  have e := f.sub (exact_density_series false hr hp t)
  have e' := g.sub (exact_density_series true hr hp t)
  have u j : (2*(r^(j+1)*C j-(r^(j+1))^2*moment (3*m) w.1 j (frequencyAngle j t)+r^(j+1)*moment (3*m) w.2 j (frequencyAngle j t))-
      2*(firstMode (A j)*C j))=2*(A j*V j-(A j)^2*U j) := by
    dsimp [U,V,A]; linear_combination -2*C j*(mode_equations (r^(j+1))).1
  have v j : (2*(r^(j+1)*moment (3*m) w.1 j (frequencyAngle j t)-(r^(j+1))^2*moment (3*m) w.2 j (frequencyAngle j t))-
      2*(secondMode (A j)*C j))=2*(A j*U j-(A j)^2*V j) := by
    dsimp [U,V,A]; linear_combination -2*C j*(mode_equations (r^(j+1))).2
  have B := tsum_of_norm_bounded major (fun j => bound j (U j) (V j) (bounds j).1 (bounds j).2)
  have D := tsum_of_norm_bounded major (fun j => bound j (V j) (U j) (bounds j).2 (bounds j).1)
  have he := e.tsum_eq
  have he' := e'.tsum_eq
  simp only [Bool.false_eq_true,if_false,if_true] at he he'
  change (∑' j : ℕ,_)=(derivativeFirst r w t-2/3)-(density false r t-2/3) at he
  change (∑' j : ℕ,_)=(derivativeSecond r w t-1/3)-(density true r t-1/3) at he'
  have b := (tsum_congr (fun j => (u j).symm)).trans he
  have d := (tsum_congr (fun j => (v j).symm)).trans he'
  rw [b,Real.norm_eq_abs] at B
  rw [d,Real.norm_eq_abs] at D
  constructor
  · convert B using 1 <;> ring
  · convert D using 1 <;> ring

end Baxter.XYZ.Honeycomb.Bethe
