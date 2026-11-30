/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootDensity
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Strict positivity of both thermodynamic nested densities.
They are sums of nonnegative odd and even convolution powers. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real Filter
open scoped Topology

def levelMode (r : ℝ) (d m : ℕ) := (resolventMode r m)^(d+1)/(1-(resolventMode r m)^2)

theorem level_hasSum {r : ℝ} (hr : 0≤r) (d m : ℕ) :
    HasSum (fun k : ℕ => resolventMode r m^(2*k+d+1)) (levelMode r d m) := by
  let s := resolventMode r m
  have h := (resolvent_bounds hr m)
  have sq : s^2<1 := by dsimp only [s]; nlinarith [sq_nonneg (resolventMode r m-1/2),mul_nonneg h.1 (sub_nonneg.mpr h.2.1)]
  have H := (hasSum_geometric_of_lt_one (sq_nonneg s) sq).mul_right (s^(d+1))
  convert! H using 1
  · funext k; change s^(2*k+d+1)=(s^2)^k*s^(d+1); rw [←pow_mul,←pow_add]; congr 1
  · dsimp only [levelMode,s]; ring

private theorem level_density_hasSum {r : ℝ} (hr : 0≤r) (h1 : r<1) (d : ℕ) (t : ℝ) :
    HasSum (fun k : ℕ => cosineDensity (fun m => resolventMode r m^(2*k+d+1)) t) (cosineDensity (levelMode r d) t) := by
  let f (k m : ℕ) := resolventMode r (m+1)^(2*k+d+1)*cos (2*((m:ℝ)+1)*t)
  have row : Summable (Function.uncurry f) := by
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).mul_of_nonneg
      ((summable_geometric_of_lt_one hr h1).mul_right r) (fun k => by positivity) (fun m => by positivity))
    rintro ⟨k,m⟩
    let s := resolventMode r (m+1)
    have hs := resolvent_bounds hr (m+1)
    have one : s≤1 := by linarith [hs.2.1]
    have sq : s^2≤1/2 := (pow_le_of_le_one hs.1 one (by norm_num : 2≠0)).trans hs.2.1
    change ‖s^(2*k+d+1)*cos _‖≤_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hs.1 _)]
    calc
      _≤s^(2*k+d+1)*1 := mul_le_mul_of_nonneg_left (abs_cos_le_one _) (pow_nonneg hs.1 _)
      _=(s^2)^k*(s^d*s) := by rw [pow_succ,pow_add,pow_mul]; ring
      _≤(1/2:ℝ)^k*(1*r^(m+1)) := by
        exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) sq _) (mul_le_mul (pow_le_one₀ hs.1 one) hs.2.2 hs.1 (by norm_num))
          (mul_nonneg (pow_nonneg hs.1 _) hs.1) (by positivity)
      _=_ := by simp [pow_succ]
  have inner (m : ℕ) : (∑' k,f k m)=levelMode r d (m+1)*cos (2*((m:ℝ)+1)*t) :=
    ((level_hasSum hr d (m+1)).mul_right _).tsum_eq
  have H := (level_hasSum hr d 0).add (row.prod.hasSum.mul_left 2)
  convert! H using 1
  unfold cosineDensity
  rw [show (∑' m,levelMode r d (m+1)*cos (2*((m:ℝ)+1)*t))=∑' m,∑' k,f k m from tsum_congr (fun m => (inner m).symm),
    row.tsum_comm]
  rfl

theorem level_density_positive {r : ℝ} (hr : 0<r) (h1 : r<1) (d : ℕ) (t : ℝ) :
    0<cosineDensity (levelMode r d) t := by
  have H := level_density_hasSum hr.le h1 d t
  obtain ⟨j,hj⟩ := eventually_atTop.1 ((resolvent_density_limit hr.le h1 t).eventually_const_lt (by norm_num : (0:ℝ)<1))
  let p := 2*j+d+1
  have rich : 0<cosineDensity (fun m => (2*resolventMode r m)^p) t := hj (2*j+d) (by omega)
  have scale : cosineDensity (fun m => (2*resolventMode r m)^p) t=
      2^p*cosineDensity (fun m => resolventMode r m^p) t := by
    simp only [cosineDensity,mul_pow,mul_assoc,tsum_mul_left]
    ring
  rw [scale] at rich
  have pos := (mul_pos_iff_of_pos_left (by positivity : (0:ℝ)<2^p)).mp rich
  exact pos.trans_le ((H.summable.le_tsum j (fun k _ => resolvent_density_nonnegative hr h1 (2*k+d) t)).trans_eq H.tsum_eq)

theorem densities_positive {r : ℝ} (hr : 0≤r) (h1 : r<1) (t : ℝ) :
    0<cosineDensity (fun m : ℕ => firstMode (r^m)) t ∧ 0<cosineDensity (fun m : ℕ => secondMode (r^m)) t := by
  rcases hr.eq_or_lt with h|h
  · subst r
    norm_num [cosineDensity,firstMode,secondMode,modeDen]
  · have f (m : ℕ) : firstMode (r^m)=levelMode r 0 m := by simpa [levelMode,resolventMode] using (mode_geometric (r^m)).1
    have g (m : ℕ) : secondMode (r^m)=levelMode r 1 m := (mode_geometric (r^m)).2
    simp only [f,g]
    exact ⟨level_density_positive h h1 0 t,level_density_positive h h1 1 t⟩

end Baxter.XYZ.Honeycomb.Bethe
