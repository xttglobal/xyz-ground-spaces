/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootMidpoints
import Baxter.XYZColourRootPressure
import Baxter.XYZColourRootSeparation

noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real Filter
open scoped Topology

def rootLogAverage {d : ℕ} (N q : ℝ) (v : Fin d → ℝ) := (∑ i,-log ‖1-(q:ℂ)*circleValue (v i)‖)/N

theorem finite_smoothing_bound {n : ℕ} (hn : 0<n) {r q : ℝ} (hr : 0≤r) (h1 : r<1) (hq : 0<q) (hb : q≤1)
    {w : Roots (2*n)} (symm : reflectRoots w=w) (eqs : RealRootEquations r w)
    (pos : ∀ x,0<derivativeSecond r w x) {M : ℝ} (upper : ∀ x,derivativeSecond r w x≤M) :
    |rootLogAverage (6*n) 1 w.2-rootLogAverage (6*n) q w.2|≤-log q/3+2*√(1-q)*(8*√(6*M)/6) := by
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have H := chord_average_bound hn hr h1 symm eqs pos upper
  unfold rootLogAverage
  rw [←sub_div,←Finset.sum_sub_distrib,abs_div,abs_of_pos (by positivity : 0<6*(n:ℝ))]
  apply (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans
  have row (i : Fin (2*n)) :
      |-log ‖1-((1:ℝ):ℂ)*circleValue (w.2 i)‖- -log ‖1-(q:ℂ)*circleValue (w.2 i)‖|≤
        -log q+2*√(1-q)*(1/√‖1-circleValue (w.2 i)‖) := by
    simpa only [Complex.ofReal_one,one_mul,neg_sub_neg,div_eq_mul_inv,one_div] using
      regularized_log_chord (circle_norm _) (equations_rootProduct_regular hn symm eqs i) hq hb
  apply (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => row i)) (by positivity)).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←Finset.mul_sum,add_div]
  push_cast
  have eq : 2*(n:ℝ)*(-log q)/(6*n)= -log q/3 := by field_simp [np.ne']; ring
  rw [eq,mul_div_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_left H (by positivity)) _

theorem log_rootProduct_average {n : ℕ} (hn : 0<n) {r : ℝ} (hr : 0≤r) (h1 : r<1)
    {w : Roots (2*n)} (symm : reflectRoots w=w) (eqs : RealRootEquations r w) :
    log (rootProduct r w.2)/(6*n)=log 2/(6*n)+rootLogAverage (6*n) 1 w.2-rootLogAverage (6*n) (r^2) w.2 := by
  have reg i := equations_rootProduct_regular hn symm eqs i
  have b i : ‖(r:ℂ)^2*circleValue (w.2 i)‖<1 := by
    simp only [norm_mul,norm_pow,circle_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg hr]
    exact pow_lt_one₀ hr h1 (by decide)
  have hp i : ‖1-(r:ℂ)^2*circleValue (w.2 i)‖≠0 := by
    apply norm_ne_zero_iff.mpr
    intro e
    have s := (sub_eq_zero.mp e).symm
    have z := b i
    rw [s,norm_one] at z
    exact lt_irrefl _ z
  have dp i : ‖1-circleValue (w.2 i)‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (reg i).symm)
  unfold rootProduct rootLogAverage
  rw [log_mul (by norm_num) (Finset.prod_ne_zero_iff.mpr (fun i _ => div_ne_zero (hp i) (dp i))),
    log_prod (fun i _ => div_ne_zero (hp i) (dp i))]
  simp_rw [log_div (hp _) (dp _)]
  simp only [Finset.sum_sub_distrib,Finset.sum_neg_distrib,Complex.ofReal_one,one_mul,Complex.ofReal_pow]
  ring

theorem limits_of_approximants (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (L e : ℕ → ℝ) (p : ℝ)
    (approx : ∀ j,∀ᶠ n in atTop,|f n-g j n|≤e j)
    (regular : ∀ j,Tendsto (g j) atTop (𝓝 (L j))) (value : Tendsto L atTop (𝓝 p)) (err : Tendsto e atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 p) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h := div_pos hε (by norm_num : 0<(3:ℝ))
  obtain ⟨j,hj,hj'⟩ := ((Metric.tendsto_nhds.mp value _ h).and (Metric.tendsto_nhds.mp err _ h)).exists
  filter_upwards [approx j,Metric.tendsto_nhds.mp (regular j) _ h] with n hn hn'
  rw [Real.dist_eq] at *
  rw [sub_zero] at hj'
  have a := abs_sub_le (f n) (g j n) p
  have b := abs_sub_le (g j n) (L j) p
  linarith [le_abs_self (e j)]

end Baxter.XYZ.Honeycomb.Bethe
