/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootLogAverage
import Baxter.XYZColourRootEmpiricalLimit

noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real Filter
open scoped Topology

theorem finite_root_pressure_limit {r : ℝ} (hr : 0≤r) (h1 : r<1) (w : (n : ℕ) → Roots (2*n))
    (H : ∀ᶠ n in atTop,reflectRoots (w n)=w n ∧ RealRootEquations r (w n) ∧
      ∀ x,0<derivativeFirst r (w n) x ∧ 0<derivativeSecond r (w n) x) :
    Tendsto (fun n : ℕ => log (rootProduct r (w n).2)/(6*n)) atTop
      (𝓝 (∑' j : ℕ,(1-(r^(j+1))^2)*secondMode (r^(j+1))/((j:ℝ)+1))) := by
  let v n := (w n).2
  let N (n : ℕ) := 6*(n:ℝ)
  have bound : ∀ᶠ n in atTop,∀ j,|realMoment (N n) (v n) (j+1)|≤1 := by
    filter_upwards [eventually_gt_atTop 0] with n hn j
    have np : 0<(n:ℝ) := by exact_mod_cast hn
    rw [realMoment,abs_div,abs_of_pos (show 0<N n by dsimp [N]; positivity)]
    apply (div_le_one (by dsimp [N]; positivity)).mpr
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _≤∑ _i : Fin (2*n),(1:ℝ) := Finset.sum_le_sum (fun _ _ => abs_cos_le_one _)
      _≤N n := by simp [N]; linarith
  have limit := second_moment_limit hr h1 w H
  have reg {q : ℝ} (hq : 0≤q) (hq1 : q<1) :
      Tendsto (fun n => rootLogAverage (N n) q (v n)) atTop (𝓝 (smoothedPressure r q)) :=
    regularized_pressure_limit v hq hq1 bound limit
  let M := 1/3+2*r/(1-r)
  have upper (n : ℕ) (hn : 0<n) (x : ℝ) : derivativeSecond r (w n) x≤M := by
    have D := (counting_derivative_bounds (by omega : 0<2*n) hr le_rfl h1 (w n) x).2
    dsimp only [M]; linarith [(abs_le.mp D).2]
  let q (j : ℕ) := 1-(1/((j:ℝ)+1))/2
  have qpos j : 0<q j := by
    have x : 1/((j:ℝ)+1)≤1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) j])
    dsimp [q]; linarith
  have qlt j : q j<1 := sub_lt_self _ (by positivity)
  have tend : Tendsto q atTop (𝓝 1) := by
    simpa only [q,zero_div,sub_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).div_const 2 |>.const_sub 1
  have cq : Tendsto q atTop (𝓝[Set.Icc 0 1] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨tend,Eventually.of_forall (fun j => ⟨(qpos j).le,(qlt j).le⟩)⟩
  have er : Tendsto (fun j => -log (q j)/3+2*√(1-q j)*(8*√(6*M)/6)) atTop (𝓝 0) := by
    have f := (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp tend
    have g := Real.continuous_sqrt.continuousAt.tendsto.comp (tend.const_sub 1)
    simpa using (f.neg.div_const 3).add ((g.const_mul 2).mul_const (8*√(6*M)/6))
  have endpoint : Tendsto (fun n => rootLogAverage (N n) 1 (v n)) atTop (𝓝 (smoothedPressure r 1)) := by
    apply limits_of_approximants _ (fun j n => rootLogAverage (N n) (q j) (v n)) _ _ _
      _ (fun j => reg (qpos j).le (qlt j)) ((pressure_smoothing hr h1).comp cq) er
    intro j
    filter_upwards [H,eventually_gt_atTop 0] with n roots hn
    exact finite_smoothing_bound hn hr h1 (qpos j) (qlt j).le roots.1 roots.2.1
      (fun x => (roots.2.2 x).2) (upper n hn)
  have num := reg (sq_nonneg r) (pow_lt_one₀ hr h1 (by decide : 2≠0))
  have offset : Tendsto (fun n : ℕ => log 2/(6*n)) atTop (𝓝 0) := by
    convert tendsto_const_div_atTop_nhds_zero_nat (log 2/6) using 1; funext n; ring
  have A := (offset.add endpoint).sub num
  rw [zero_add,pressure_series_difference hr h1] at A
  simp only [pow_mul,pow_right_comm r 2] at A
  apply A.congr'
  filter_upwards [H,eventually_gt_atTop 0] with n roots hn
  exact (log_rootProduct_average hn hr h1 roots.1 roots.2.1).symm

/-- The physical nested-root eigenvalue formula converges on the explicit
finite contraction branch throughout its complete parameter interval. -/
theorem crystal_root_pressure_limit {r : ℝ} (hr : 0≤r) (hb : r≤1/17) :
    let w := fun n : ℕ => if h : 0<2*n then crystalBranch h hr hb else (0 : Roots (2*n))
    Tendsto (fun n : ℕ => log (rootProduct r (w n).2)/(6*n)) atTop
      (𝓝 (∑' j : ℕ,(1-(r^(j+1))^2)*secondMode (r^(j+1))/((j:ℝ)+1))) := by
  apply finite_root_pressure_limit hr (by linarith)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0<2*n := by omega
  simp only [dif_pos hp]
  exact ⟨crystalBranch_reflects hp hr hb,crystalBranch_equations hp hr hb,small_counting_positive hp hr hb _⟩

end Baxter.XYZ.Honeycomb.Bethe
