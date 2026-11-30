/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootGram
import Baxter.XYZColourRootFejer
import Mathlib.Analysis.Normed.Group.Tannery

noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real Filter Finset
open scoped Topology

def resolventMode (r : ℝ) (j : ℕ) := spinResolvent (r^j)

theorem resolvent_bounds {r : ℝ} (hr : 0≤r) (m : ℕ) :
    0≤resolventMode r m ∧ resolventMode r m≤1/2 ∧ resolventMode r m≤r^m := by
  let a := r^m
  have a0 : 0≤a := by dsimp [a]; positivity
  have den : 0<1+a^2 := by positivity
  change 0≤a/(1+a^2) ∧ a/(1+a^2)≤1/2 ∧ a/(1+a^2)≤a
  exact ⟨div_nonneg a0 den.le,(div_le_iff₀ den).mpr (by nlinarith [sq_nonneg (a-1)]),
    div_le_self a0 (by nlinarith [sq_nonneg a])⟩

theorem resolvent_strict {r : ℝ} (hr : 0≤r) (hr1 : r<1) (m : ℕ) :
    2*resolventMode r (m+1)<1 := by
  let a := r^(m+1)
  have h : a<1 := pow_lt_one₀ hr hr1 (by omega)
  have den : 0<1+a^2 := by positivity
  change 2*(a/(1+a^2))<1
  rw [←mul_div_assoc,div_lt_iff₀ den]
  nlinarith [sq_pos_of_pos (sub_pos.mpr h)]

theorem resolvent_zero (r : ℝ) : resolventMode r 0=1/2 := by norm_num [resolventMode,spinResolvent]

theorem resolvent_summable {r : ℝ} (hr : 0≤r) (h1 : r<1) (p : ℕ) :
    Summable (fun m : ℕ => resolventMode r (m+1)^(p+1)) := by
  apply Summable.of_nonneg_of_le (fun i => pow_nonneg (resolvent_bounds hr _).1 _) _
    ((summable_geometric_of_lt_one hr h1).mul_right r)
  intro m
  rw [←pow_succ]
  exact (pow_le_of_le_one (resolvent_bounds hr _).1 (by linarith [(resolvent_bounds hr (m+1)).2.1])
    (by omega)).trans (resolvent_bounds hr _).2.2

theorem resolvent_density_nonnegative {r : ℝ} (hr : 0<r) (h1 : r<1) (p : ℕ) (t : ℝ) :
    0≤cosineDensity (fun m => resolventMode r m^(p+1)) t := by
  apply cosine_nonnegative (a:=fun m => resolventMode r m^(p+1)) _ (resolvent_summable hr.le h1 p)
    (fun m => pow_nonneg (resolvent_bounds hr.le m).1 _)
  intro n
  exact resolvent_power_positive n hr (p+1)

/-- After dividing by the mass, high convolution powers tend to the
uniform density. Only geometric domination of their Fourier modes is needed. -/
theorem resolvent_density_limit {r : ℝ} (hr : 0≤r) (h1 : r<1) (t : ℝ) :
    Tendsto (fun p : ℕ => cosineDensity (fun m => (2*resolventMode r m)^(p+1)) t) atTop (𝓝 1) := by
  let g (p m : ℕ) := (2*resolventMode r (m+1))^(p+1)*cos (2*((m:ℝ)+1)*t)
  have lim (m : ℕ) : Tendsto (fun p => g p m) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (mul_nonneg (by norm_num : (0:ℝ)≤2) (resolvent_bounds hr (m+1)).1) (resolvent_strict hr h1 m)
    simpa [g,pow_succ] using (h.mul_const (2*resolventMode r (m+1))).mul_const (cos (2*((m:ℝ)+1)*t))
  have bound (p m : ℕ) : ‖g p m‖≤r^m*(2*r) := by
    have non := mul_nonneg (by norm_num : (0:ℝ)≤2) (resolvent_bounds hr (m+1)).1
    have b := pow_le_of_le_one non (resolvent_strict hr h1 m).le (show p+1≠0 by omega)
    dsimp only [g]
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg non _)]
    calc
      _≤(2*resolventMode r (m+1))^(p+1)*1 := mul_le_mul_of_nonneg_left (abs_cos_le_one _) (pow_nonneg non _)
      _≤2*resolventMode r (m+1) := by simpa only [mul_one] using b
      _≤r^m*(2*r) := by have H := (resolvent_bounds hr (m+1)).2.2; rw [pow_succ] at H; linarith
  have H := tendsto_tsum_of_dominated_convergence ((summable_geometric_of_lt_one hr h1).mul_right (2*r))
    lim (Eventually.of_forall bound)
  simpa [cosineDensity,resolvent_zero,g] using (H.const_mul 2).const_add 1

theorem mode_geometric (a : ℝ) :
    firstMode a=spinResolvent a/(1-(spinResolvent a)^2) ∧
      secondMode a=(spinResolvent a)^2/(1-(spinResolvent a)^2) := by
  have den : 1+a^2≠0 := by positivity
  have den' : (1+a^2)^2-a^2=modeDen a := by unfold modeDen; ring
  have h : 1-(spinResolvent a)^2=modeDen a/(1+a^2)^2 := by
    rw [spinResolvent,div_pow,←den']
    field_simp
  rw [h,firstMode,secondMode,spinResolvent]
  constructor <;> field_simp [(modeDen_pos a).ne']

end Baxter.XYZ.Honeycomb.Bethe
