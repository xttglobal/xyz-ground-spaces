/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootLogSeries
import Baxter.XYZColourRootModes
import Mathlib.Analysis.Normed.Group.Tannery

noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real Filter
open scoped Topology

def smoothedPressure (r q : ℝ) := ∑' j : ℕ,q^(j+1)/((j:ℝ)+1)*secondMode (r^(j+1))

theorem pressure_smoothing {r : ℝ} (hr : 0≤r) (h1 : r<1) :
    Tendsto (smoothedPressure r) (𝓝[Set.Icc 0 1] 1) (𝓝 (smoothedPressure r 1)) := by
  apply tendsto_tsum_of_dominated_convergence ((summable_geometric_of_lt_one hr h1).mul_right r)
  · intro j; exact ((by fun_prop : Continuous (fun q : ℝ => q^(j+1)/((j:ℝ)+1)*secondMode (r^(j+1)))).tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with q hq j
    have ⟨_,_,lo,hi⟩ := mode_bounds (pow_nonneg hr (j+1))
    have a := pow_le_one₀ hq.1 hq.2 (n:=j+1)
    have b := pow_le_one₀ hr h1.le (n:=j+1)
    have den : 0≤q^(j+1)/((j:ℝ)+1) := div_nonneg (pow_nonneg hq.1 _) (by positivity)
    have upper : q^(j+1)/((j:ℝ)+1)≤1 := by apply (div_le_iff₀ (by positivity)).mpr; nlinarith
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg den lo),←pow_succ]
    calc
      _≤1*(r^(j+1))^2 := mul_le_mul upper hi lo (by norm_num)
      _≤r^(j+1) := by rw [one_mul]; exact pow_le_of_le_one (pow_nonneg hr _) b (by norm_num : 2≠0)

theorem regularized_pressure_limit {d : ℕ → ℕ} {N : ℕ → ℝ} (v : (n : ℕ) → Fin (d n) → ℝ)
    {r q : ℝ} (hq : 0≤q) (h1 : q<1)
    (bound : ∀ᶠ n in atTop,∀ j,|realMoment (N n) (v n) (j+1)|≤1)
    (lim : ∀ j : ℕ,Tendsto (fun n => realMoment (N n) (v n) (j+1)) atTop (𝓝 (secondMode (r^(j+1))))) :
    Tendsto (fun n => (∑ i,-log ‖1-(q:ℂ)*circleValue (v n i)‖)/(N n)) atTop (𝓝 (smoothedPressure r q)) := by
  have H := tendsto_tsum_of_dominated_convergence (f:=fun n (j : ℕ) => q^(j+1)/((j:ℝ)+1)*realMoment (N n) (v n) (j+1))
    ((summable_geometric_of_lt_one hq h1).mul_right q) (fun j => (lim j).const_mul _) (by
      filter_upwards [bound] with n hn j
      have a : 0≤q^(j+1)/((j:ℝ)+1) := by positivity
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg a,←pow_succ]
      calc
        _≤q^(j+1)/((j:ℝ)+1)*1 := mul_le_mul_of_nonneg_left (hn j) a
        _≤q^(j+1) := by rw [mul_one]; exact div_le_self (pow_nonneg hq _) (by linarith [Nat.cast_nonneg (α:=ℝ) j]))
  change Tendsto _ _ (𝓝 (∑' j : ℕ,q^(j+1)/((j:ℝ)+1)*secondMode (r^(j+1))))
  exact H.congr' (Eventually.of_forall (fun n => (empirical_log_factor (N n) (v n) hq h1).tsum_eq))

theorem pressure_series_difference {r : ℝ} (hr : 0≤r) (h1 : r<1) :
    smoothedPressure r 1-smoothedPressure r (r^2)=
      ∑' j : ℕ,(1-r^(2*(j+1)))*secondMode (r^(j+1))/((j:ℝ)+1) := by
  have S {q : ℝ} (hq : 0≤q) (hq1 : q≤1) : Summable (fun j : ℕ => q^(j+1)/((j:ℝ)+1)*secondMode (r^(j+1))) := by
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hr h1).mul_right r)
    intro j
    obtain ⟨_,_,l,u⟩ := mode_bounds (pow_nonneg hr (j+1))
    have b : q^(j+1)/((j:ℝ)+1)≤1 := (div_le_iff₀ (by positivity)).mpr (by
      linarith [pow_le_one₀ hq hq1 (n:=j+1),Nat.cast_nonneg (α:=ℝ) j])
    have e := pow_le_of_le_one (pow_nonneg hr (j+1)) (pow_le_one₀ hr h1.le) (by norm_num : 2≠0)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) l),←pow_succ]
    simpa only [one_mul] using mul_le_mul b (u.trans e) l (by norm_num : (0:ℝ)≤1)
  unfold smoothedPressure
  rw [←(S (by norm_num) (le_refl 1)).tsum_sub (S (sq_nonneg r) (pow_le_one₀ hr h1.le))]
  apply tsum_congr
  intro j
  rw [one_pow,←pow_mul]
  ring

end Baxter.XYZ.Honeycomb.Bethe
