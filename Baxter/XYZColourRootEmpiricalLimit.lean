/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootDiscrepancy
import Baxter.XYZColourRootDerivativeBounds
import Baxter.XYZColourRootLogSeries

noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real Filter
open scoped Topology

theorem density_moment_limits {r : ℝ} (hr : 0≤r) (h1 : r<1) (w : (n : ℕ) → Roots (2*n))
    (H : ∀ᶠ n in atTop,reflectRoots (w n)=w n ∧ RealRootEquations r (w n) ∧
      ∀ x,0<derivativeFirst r (w n) x ∧ 0<derivativeSecond r (w n) x) (j : ℕ) (θ : ℝ) :
    Tendsto (fun n : ℕ => moment (6*n) (w n).1 j θ) atTop (𝓝 (firstMode (r^(j+1))*cos θ)) ∧
      Tendsto (fun n : ℕ => moment (6*n) (w n).2 j θ) atTop (𝓝 (secondMode (r^(j+1))*cos θ)) := by
  let C := (4/3)*(2*((j:ℝ)+1)*π)/6
  have E : ∀ᶠ n : ℕ in atTop,
      |moment (6*n) (w n).1 j θ-firstMode (r^(j+1))*cos θ|≤C/n ∧
      |moment (6*n) (w n).2 j θ-secondMode (r^(j+1))*cos θ|≤C/n := by
    filter_upwards [H,eventually_gt_atTop 0] with n roots hn
    have G := finite_mode_discrepancy (by omega : 0<2*n) hr h1 roots.1 roots.2.1 roots.2.2 j θ
    dsimp only at G
    rw [Nat.cast_mul,Nat.cast_ofNat,show 3*(2*(n:ℝ))=6*n by ring] at G
    have e : (4/3:ℝ)*(2*((j:ℝ)+1)*π/(6*n))=C/n := by dsimp only [C]; ring
    rwa [e] at G
  have lim {f : ℕ → ℝ} {l : ℝ} (b : ∀ᶠ n in atTop,|f n-l|≤C/n) : Tendsto f atTop (𝓝 l) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have S := Metric.tendsto_nhds.mp (tendsto_const_div_atTop_nhds_zero_nat C) ε he
    filter_upwards [S,b] with n hn hb
    rw [Real.dist_eq,sub_zero] at hn
    rw [Real.dist_eq]
    exact hb.trans_lt ((le_abs_self _).trans_lt hn)
  exact ⟨lim (E.mono (fun _ t => t.1)),lim (E.mono (fun _ t => t.2))⟩

theorem second_moment_limit {r : ℝ} (hr : 0≤r) (h1 : r<1) (w : (n : ℕ) → Roots (2*n))
    (H : ∀ᶠ n in atTop,reflectRoots (w n)=w n ∧ RealRootEquations r (w n) ∧
      ∀ x,0<derivativeFirst r (w n) x ∧ 0<derivativeSecond r (w n) x) (j : ℕ) :
    Tendsto (fun n : ℕ => realMoment (6*n) (w n).2 (j+1)) atTop (𝓝 (secondMode (r^(j+1)))) := by
  simpa only [realMoment,moment,testWave,Int.cast_add,Int.cast_natCast,Int.cast_one,Nat.cast_add,Nat.cast_one,
    add_zero,cos_zero,mul_one] using (density_moment_limits hr h1 w H j 0).2

theorem crystal_second_moment_limit {r : ℝ} (hr : 0≤r) (hb : r≤1/17) (j : ℕ) :
    let w := fun n : ℕ => if h : 0<2*n then crystalBranch h hr hb else (0 : Roots (2*n))
    Tendsto (fun n : ℕ => realMoment (6*n) (w n).2 (j+1)) atTop (𝓝 (secondMode (r^(j+1)))) := by
  apply second_moment_limit hr (by linarith) _ _ j
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0<2*n := by omega
  simp only [dif_pos hp]
  exact ⟨crystalBranch_reflects hp hr hb,crystalBranch_equations hp hr hb,small_counting_positive hp hr hb _⟩

end Baxter.XYZ.Honeycomb.Bethe
