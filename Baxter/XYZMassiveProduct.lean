/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZEntropyProduct
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries

noncomputable section
open Filter Real
open scoped Topology
namespace Baxter.XYZ

private def qInteger (r : ℝ) (n : ℕ) := ∑ i ∈ Finset.range n,(r^2)^i

private theorem qInteger_bound (r : ℝ) (n : ℕ) :
    ((n:ℝ)+1)*r^n ≤ qInteger r (n+1) := by
  have hh (i : ℕ) (hi : i∈Finset.range (n+1)) :
      2*r^n ≤ (r^2)^i+(r^2)^(n-i) := by
    have e : i+(n-i)=n := by have := Finset.mem_range.mp hi; omega
    have h : r^i*r^(n-i)=r^n := by rw [←pow_add,e]
    have s := sq_nonneg (r^i-r^(n-i))
    rw [pow_right_comm r 2 i,pow_right_comm r 2 (n-i)]
    nlinarith only [s,h]
  have H := Finset.sum_le_sum hh
  have ref := Finset.sum_range_reflect (fun i => (r^2)^i) (n+1)
  simp only [Nat.add_sub_cancel] at ref
  simp only [Finset.sum_add_distrib,ref,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at H
  unfold qInteger
  linarith only [H]

private theorem qInteger_positive {r : ℝ} (hr : 0<r) (n : ℕ) : 0<qInteger r (n+1) :=
  lt_of_lt_of_le (by positivity) (qInteger_bound r n)

private def massiveTerm (r : ℝ) (j : ℕ) :=
  log (1+(r^(3*j+1))^2/(qInteger r (3*j+1)*qInteger r (3*j+3)))

/-- Product formula at positive anisotropy, in per-vertex units, with r equal
to the reciprocal of the deformation parameter. -/
def massiveLogProduct (r : ℝ) := ((-log r)/3 + ∑' j,massiveTerm r j)/2

/-- Each factor has the original three geometric powers of the massive
honeycomb loop formula. The geometric sums remove its singularity at r=1. -/
theorem massive_product_formula {r : ℝ} (hr : 0<r) (h1 : r<1) :
    massiveLogProduct r=((-log r)/3 + ∑' j : ℕ,
      log ((1-(r^2)^(3*j+2))^2/((1-(r^2)^(3*j+1))*(1-(r^2)^(3*j+3)))))/2 := by
  unfold massiveLogProduct
  congr 2
  apply tsum_congr
  intro j
  apply congrArg log
  let a := 3*j+1
  let t := r^2
  have e (n) : qInteger r n*(1-t)=1-t^n := geom_sum_mul_neg t n
  have ht : t<1 := by dsimp [t]; nlinarith
  have t₀ : 0≤t := sq_nonneg _
  have n₁ : 0<1-t^a := sub_pos.mpr (pow_lt_one₀ t₀ ht (by dsimp [a]; omega))
  have n₂ : 0<1-t^(a+2) := sub_pos.mpr (pow_lt_one₀ t₀ ht (by omega))
  have q₁ := qInteger_positive hr (3*j)
  have q₂ := qInteger_positive hr (3*j+2)
  change 1+(r^a)^2/(qInteger r a*qInteger r (a+2)) =
    (1-t^(a+1))^2/((1-t^a)*(1-t^(a+2)))
  rw [pow_right_comm r a 2]
  change 1+t^a/(qInteger r a*qInteger r (a+2))=_
  have factors : (1-t^a)*(1-t^(a+2))=(qInteger r a*qInteger r (a+2))*(1-t)^2 := by
    rw [←e a,←e (a+2)]; ring
  have num : (1-t^(a+1))^2=(1-t^a)*(1-t^(a+2))+t^a*(1-t)^2 := by
    rw [pow_succ,pow_add]; ring
  rw [num,factors]
  field_simp [show qInteger r a≠0 from q₁.ne',show qInteger r (a+2)≠0 from q₂.ne',sub_ne_zero.mpr ht.ne']

private def majorant (j : ℕ) : ℝ := 1/((j:ℝ)+1)^2

private theorem majorant_summable : Summable majorant := by
  have h := (summable_nat_add_iff (f:=fun j : ℕ => 1/(j:ℝ)^2) 1).mpr
    (summable_one_div_nat_pow.mpr (by decide : 1<2))
  change Summable (fun j : ℕ => 1/((j:ℝ)+1)^2)
  simpa using h

private theorem term_bound {r : ℝ} (hr : 0<r) (j : ℕ) : ‖massiveTerm r j‖ ≤ majorant j := by
  let n := 3*j
  have h₁ := qInteger_bound r n
  have h₂ := qInteger_bound r (n+2)
  have q₁ := qInteger_positive hr n
  have q₂ := qInteger_positive hr (n+2)
  have h := mul_le_mul h₁ h₂ (by positivity) q₁.le
  have e : r^n*r^(n+2)=(r^(n+1))^2 := by rw [←pow_add,←pow_mul]; congr 1; omega
  have scale : ((j:ℝ)+1)^2*(r^(n+1))^2 ≤ qInteger r (n+1)*qInteger r (n+3) := by
    calc
      _ ≤ ((n:ℝ)+1)*((↑(n+2):ℝ)+1)*(r^(n+1))^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        dsimp [n]; push_cast; nlinarith
      _ = (((n:ℝ)+1)*r^n)*((↑(n+2)+1)*r^(n+2)) := by rw [←e]; ring
      _ ≤ _ := h
  let u := (r^(n+1))^2/(qInteger r (n+1)*qInteger r (n+3))
  have hu : 0≤u := div_nonneg (sq_nonneg _) (mul_pos q₁ q₂).le
  change ‖log (1+u)‖ ≤ 1/((j:ℝ)+1)^2
  rw [Real.norm_eq_abs,abs_of_nonneg (log_nonneg (by linarith))]
  apply (show log (1+u) ≤ u by linarith only [log_le_sub_one_of_pos (by linarith : 0<1+u)]).trans
  exact (div_le_div_iff₀ (mul_pos q₁ q₂) (by positivity)).mpr (by simpa [mul_comm] using scale)

private theorem term_one (j : ℕ) : massiveTerm 1 j=log ((3*(j:ℝ)+2)^2/((3*j+1)*(3*j+3))) := by
  unfold massiveTerm qInteger
  simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  congr 1
  field_simp
  ring

/-- At the critical loop weight the massive product converges to Baxter's
Gamma expression in the normalization of one honeycomb vertex. -/
theorem massive_product_critical_limit :
    Tendsto massiveLogProduct (𝓝 (1:ℝ)) (𝓝 ((log (Gamma (1/3))-2*log (Gamma (2/3)))/2)) := by
  have hb := majorant_summable
  have hsum : Summable (massiveTerm 1) := hb.of_norm_bounded (term_bound (by norm_num))
  have limit := tendsto_tsum_of_dominated_convergence (𝓕:=𝓝 (1:ℝ)) hb
    (f:=fun r j => massiveTerm r j) (g:=massiveTerm 1)
    (fun j => by
      unfold massiveTerm qInteger
      apply Tendsto.log
      · change ContinuousAt (fun r : ℝ => 1+(r^(3*j+1))^2/(qInteger r (3*j+1)*qInteger r (3*j+3))) 1
        have hc (n : ℕ) : Continuous (fun r : ℝ => qInteger r n) := by unfold qInteger; fun_prop
        exact continuousAt_const.add (((continuousAt_id.pow _).pow 2).div
          ((hc _).continuousAt.mul (hc _).continuousAt)
          (mul_ne_zero (qInteger_positive (by norm_num : (0:ℝ)<1) (3*j)).ne'
            (qInteger_positive (by norm_num : (0:ℝ)<1) (3*j+2)).ne'))
      · positivity)
    (by filter_upwards [lt_mem_nhds (show (0:ℝ)<1 by norm_num)] with r hr using term_bound hr)
  have partialLimit := (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul (1/2:ℝ)
  have endpoint : (1/2:ℝ)*(∑' j,massiveTerm 1 j)=(log (Gamma (1/3))-2*log (Gamma (2/3)))/2 :=
    tendsto_nhds_unique (partialLimit.congr (fun n => by
      change (1/2:ℝ)*(∑ j ∈ Finset.range (n+1),massiveTerm 1 j)=baxterLogProduct n
      simp only [baxterLogProduct,term_one])) baxter_log_product_limit
  have first : Tendsto (fun r : ℝ => -log r/3) (𝓝 1) (𝓝 0) := by
    simpa using ((Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.neg.div_const 3)
  have e : (0+(∑' j,massiveTerm 1 j))/2=(log (Gamma (1/3))-2*log (Gamma (2/3)))/2 := by
    rw [zero_add,←endpoint]; ring
  exact e ▸ (first.add limit).div_const 2

end Baxter.XYZ
