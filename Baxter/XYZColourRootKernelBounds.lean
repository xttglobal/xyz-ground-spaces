/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootDerivativeBounds

noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real

theorem linear_geometric {R : ℝ} (hR : 0≤R) (h1 : R<1) :
    HasSum (fun j : ℕ => ((j:ℝ)+1)*R^j) (1/(1-R)^2) := by
  have a := hasSum_coe_mul_geometric_of_norm_lt_one (r:=R) (by simpa [Real.norm_of_nonneg hR] using h1)
  have b := hasSum_geometric_of_lt_one hR h1
  convert! a.add b using 1
  · funext j; ring
  · field_simp [(sub_pos.mpr h1).ne']; ring

theorem kernel_lipschitz {r R : ℝ} (hr : 0≤r) (hb : r≤R) (h1 : R<1) (x y : ℝ) :
    |phaseKernel r x-phaseKernel r y|≤(4*R/(1-R)^2)*|x-y| := by
  let F (j : ℕ) (z : ℝ) := r^(j+1)*cos (2*((j:ℝ)+1)*z)
  have H {z : ℝ} : Summable (fun j => F j z) := by
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hr (hb.trans_lt h1)).mul_right r)
    intro j
    dsimp only [F]
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hr _),←pow_succ]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_cos_le_one (2*((j:ℝ)+1)*z)) (pow_nonneg hr (j+1))
  have bound (j : ℕ) : ‖F j x-F j y‖≤(((j:ℝ)+1)*R^j)*(2*R*|x-y|) := by
    dsimp only [F]
    rw [Real.norm_eq_abs,←mul_sub,abs_mul,abs_of_nonneg (pow_nonneg hr _)]
    apply (mul_le_mul_of_nonneg_left (abs_cos_sub_cos_le _ _) (pow_nonneg hr (j+1))).trans
    rw [←mul_sub,abs_mul,abs_of_nonneg (show 0≤2*((j:ℝ)+1) by positivity)]
    calc
      _≤R^(j+1)*(2*((j:ℝ)+1)*|x-y|) := by gcongr
      _=_ := by rw [pow_succ]; ring
  have v := tsum_of_norm_bounded ((linear_geometric (hr.trans hb) h1).mul_right (2*R*|x-y|)) bound
  change |(1+2*∑' j,F j x)-(1+2*∑' j,F j y)|≤_
  rw [add_sub_add_left_eq_sub,←mul_sub,←(H (z:=x)).tsum_sub (H (z:=y)),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [Real.norm_eq_abs] at v
  calc
    _≤2*((1/(1-R)^2)*(2*R*|x-y|)) := mul_le_mul_of_nonneg_left v (by norm_num)
    _=_ := by ring

end Baxter.XYZ.Honeycomb.Bethe
