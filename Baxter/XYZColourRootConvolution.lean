/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootMoments

/-! Signed empirical convolutions. The same expansion applies to roots
and to tangent displacements in the finite Bethe Jacobian. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real

def signedMoment {d : ℕ} (N : ℝ) (q h : Fin d → ℝ) (k : ℕ) (θ : ℝ) :=
  (∑ i,h i*testWave (k:ℤ) θ (q i))/N

def kernelRow {d : ℕ} (N : ℝ) (r : ℝ) (q h : Fin d → ℝ) (t : ℝ) :=
  (∑ i,h i*phaseKernel r (t-q i))/N

theorem kernelRow_expansion {d : ℕ} (N : ℝ) {r : ℝ} (hr : 0≤r) (hb : r<1) (q h : Fin d → ℝ) (t : ℝ) :
    HasSum (fun j : ℕ => 2*r^(j+1)*signedMoment N q h (j+1) (-2*((j:ℝ)+1)*t))
      (kernelRow N r q h t-(∑ i,h i)/N) := by
  have row (i : Fin d) : HasSum (fun j : ℕ => r^(j+1)*cos (2*((j:ℝ)+1)*(t-q i)))
      (∑' j : ℕ,r^(j+1)*cos (2*((j:ℝ)+1)*(t-q i))) := by
    apply Summable.hasSum
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hr hb).mul_right r)
    intro j
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hr _),←pow_succ]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_cos_le_one (2*((j:ℝ)+1)*(t-q i))) (pow_nonneg hr (j+1))
  have S := (hasSum_sum (s:=Finset.univ) (fun i _ => (row i).mul_left (2*h i))).div_const N
  convert! S using 1
  · funext j
    rw [signedMoment,←mul_div_assoc,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    unfold testWave
    push_cast
    rw [show 2*((j:ℝ)+1)*q i+-2*((j:ℝ)+1)*t= -(2*((j:ℝ)+1)*(t-q i)) by ring,cos_neg]
    ring
  · rw [kernelRow,←sub_div,←Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    unfold phaseKernel
    ring

theorem kernelRow_moment {d : ℕ} (N : ℝ) {r : ℝ} (hr : 0≤r) (hb : r<1) (q h : Fin d → ℝ)
    (a : ℝ) (k : ℕ) (θ : ℝ) :
    momentIntegral (kernelRow N r q h) a k θ=r^(k+1)*signedMoment N q h (k+1) θ := by
  have sum (x : ℝ) : testWave (k+1) θ x*kernelRow N r q h x=
      (∑ i,h i*(testWave (k+1) θ x*phaseKernel r (x-q i)))/N := by
    rw [kernelRow,←mul_div_assoc,Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro i _; ring
  unfold momentIntegral signedMoment
  simp_rw [sum]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul,kernel_fourier hr hb k θ _ a]
    rw [←mul_div_assoc,Finset.mul_sum]
    have eq : (∑ i,h i*(π*r^(k+1)*testWave (k+1) θ (q i)))=
        π*∑ i,r^(k+1)*(h i*testWave (k+1) θ (q i)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [eq]; field_simp [pi_ne_zero]; norm_cast
  · intro i _
    apply Continuous.intervalIntegrable
    exact continuous_const.mul ((by fun_prop [testWave] : Continuous (testWave (k+1) θ)).mul
        ((phaseKernel_continuous hr hb).comp (continuous_id.sub continuous_const)))

end Baxter.XYZ.Honeycomb.Bethe
