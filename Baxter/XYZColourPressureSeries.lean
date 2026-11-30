/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZMassiveProduct
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Normed.Ring.InfiniteSum

noncomputable section
open Real
namespace Baxter.XYZ.Honeycomb

private def term (t : ℝ) (j k : ℕ) :=
  (t^(k+1))^(3*j+1)*(1-t^(k+1))^2/((k:ℝ)+1)

private theorem term_summable {t : ℝ} (h0 : 0≤t) (h1 : t<1) :
    Summable (fun p : ℕ×ℕ => term t p.1 p.2) := by
  have hg := summable_geometric_of_lt_one h0 h1
  have hg' : Summable (fun n : ℕ => ‖t^n‖) := hg.norm
  have hp := summable_mul_of_summable_norm hg' hg'
  refine hp.of_norm_bounded fun ⟨j,k⟩ => ?_
  have ht : t^(k+1)≤1 := pow_le_one₀ h0 h1.le
  have a : 0≤t^(k+1) := pow_nonneg h0 _
  have b : (1-t^(k+1))^2≤1 := by nlinarith [mul_nonneg a (sub_nonneg.mpr ht)]
  have c : (t^(k+1))^(3*j+1)≤t^j*t^k := by
    rw [←pow_mul,←pow_add]
    apply pow_le_pow_of_le_one h0 h1.le
    nlinarith [Nat.zero_le (3*j*k)]
  have pos : 0≤term t j k := by unfold term; positivity
  rw [Real.norm_of_nonneg pos]
  unfold term
  calc
    _ ≤ (t^(k+1))^(3*j+1)*(1-t^(k+1))^2 := div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) k])
    _ ≤ (t^(k+1))^(3*j+1)*1 := mul_le_mul_of_nonneg_left b (by positivity)
    _ ≤ _ := by simpa using c

private theorem sum_modes {t : ℝ} (h0 : 0≤t) (h1 : t<1) (j : ℕ) :
    (∑' k,term t j k)=log ((1-t^(3*j+2))^2/((1-t^(3*j+1))*(1-t^(3*j+3)))) := by
  let a := 3*j+1
  have lt (m : ℕ) (hm : 0<m) : t^m<1 := pow_lt_one₀ h0 h1 hm.ne'
  have H (m : ℕ) (hm : 0<m) := Real.hasSum_pow_div_log_of_abs_lt_one
    (show |t^m|<1 by rw [abs_of_nonneg (pow_nonneg h0 _)]; exact lt m hm)
  have ha : 0<a := by dsimp [a]; omega
  have h := ((H a ha).sub ((H (a+1) (by omega)).mul_left 2)).add (H (a+2) (by omega))
  have eq (k : ℕ) : term t j k=
      (t^a)^(k+1)/((k:ℝ)+1)-2*((t^(a+1))^(k+1)/((k:ℝ)+1))+(t^(a+2))^(k+1)/((k:ℝ)+1) := by
    change (t^(k+1))^a*(1-t^(k+1))^2/((k:ℝ)+1)=_
    simp only [pow_right_comm t _ (k+1),pow_add]
    ring
  rw [tsum_congr eq,h.tsum_eq]
  change _=log ((1-t^(a+1))^2/((1-t^a)*(1-t^(a+2))))
  have pos (m : ℕ) (hm : 0<m) : 0<1-t^m := sub_pos.mpr (lt m hm)
  rw [Real.log_div (pow_ne_zero _ (pos _ (by omega)).ne') (mul_ne_zero (pos _ ha).ne' (pos _ (by omega)).ne'),
    Real.log_mul (pos _ ha).ne' (pos _ (by omega)).ne',Real.log_pow]
  ring

private theorem sum_cells {t : ℝ} (h0 : 0≤t) (h1 : t<1) (k : ℕ) :
    (∑' j,term t j k)=
    t^(k+1)*(1-t^(k+1))/(1+t^(k+1)+(t^(k+1))^2)/((k:ℝ)+1) := by
  let a := t^(k+1)
  have a0 : 0≤a := pow_nonneg h0 _
  have a1 : a<1 := pow_lt_one₀ h0 h1 (by omega)
  have e (j : ℕ) : term t j k=(a*(1-a)^2/((k:ℝ)+1))*(a^3)^j := by
    unfold term
    change a^(3*j+1)*(1-a)^2/((k:ℝ)+1)=_
    rw [pow_succ,pow_mul]
    ring
  rw [tsum_congr e,tsum_mul_left,tsum_geometric_of_lt_one (pow_nonneg a0 _) (pow_lt_one₀ a0 a1 (by decide))]
  change _=a*(1-a)/(1+a+a^2)/((k:ℝ)+1)
  have denom : 0<1+a+a^2 := by positivity
  have den3 : 0<1-a^3 := sub_pos.mpr (pow_lt_one₀ a0 a1 (by decide))
  field_simp [denom.ne',den3.ne']
  ring

/-- The Fourier pressure from the second-level root distribution has
exactly the massive honeycomb product, including its crystal normalization. -/
theorem massive_pressure_series {r : ℝ} (hr : 0<r) (h1 : r<1) :
    2*massiveLogProduct r+log r/3 =
      ∑' k : ℕ,(r^2)^(k+1)*(1-(r^2)^(k+1))/(1+(r^2)^(k+1)+((r^2)^(k+1))^2)/((k:ℝ)+1) := by
  let t := r^2
  have t0 : 0≤t := sq_nonneg _
  have t1 : t<1 := pow_lt_one₀ hr.le h1 (by decide)
  rw [massive_product_formula hr h1]
  change 2*((-log r/3 + ∑' j,log ((1-t^(3*j+2))^2/((1-t^(3*j+1))*(1-t^(3*j+3)))))/2)+log r/3=_
  rw [show 2*((-log r/3 + ∑' j,log ((1-t^(3*j+2))^2/((1-t^(3*j+1))*(1-t^(3*j+3)))))/2)+log r/3=
      ∑' j,log ((1-t^(3*j+2))^2/((1-t^(3*j+1))*(1-t^(3*j+3)))) by ring]
  exact ((tsum_congr (sum_modes t0 t1)).symm.trans (term_summable t0 t1).prod_symm.tsum_comm).trans
    (tsum_congr (sum_cells t0 t1))

end Baxter.XYZ.Honeycomb

