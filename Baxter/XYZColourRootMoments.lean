/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootFourier
import Baxter.XYZColourRootCountingFunctions
import Mathlib.Analysis.Normed.Group.FunctionSeries

noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real MeasureTheory

def moment {d : ℕ} (N : ℝ) (q : Fin d → ℝ) (k : ℕ) (θ : ℝ) :=
  (∑ i,testWave (k+1) θ (q i))/N

def momentIntegral (g : ℝ → ℝ) (a : ℝ) (k : ℕ) (θ : ℝ) :=
  (∫ x in a..a+π,testWave (k+1) θ x*g x)/π

theorem phaseKernel_continuous {r : ℝ} (hr : 0≤r) (h1 : r<1) : Continuous (phaseKernel r) := by
  apply Continuous.const_add
  apply Continuous.const_mul
  apply continuous_tsum (u:=fun j : ℕ => r^j*r)
  · intro j; fun_prop
  · exact (summable_geometric_of_lt_one hr h1).mul_right r
  · intro j x
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hr _)]
    simpa only [pow_succ,mul_one] using mul_le_mul_of_nonneg_left (abs_cos_le_one (2*((j:ℝ)+1)*x)) (pow_nonneg hr (j+1))

theorem counting_continuous {m : ℕ} {r : ℝ} (hr : 0≤r) (h1 : r<1) (w : Roots m) :
    Continuous (derivativeFirst r w) ∧ Continuous (derivativeSecond r w) := by
  have cont {s : ℝ} (hs : 0≤s) (hs1 : s<1) {n : ℕ} (q : Fin n → ℝ) :
      Continuous (fun t => (∑ i,phaseKernel s (t-q i))/(3*(m:ℝ))) :=
    (continuous_finsetSum _ (fun i _ => (phaseKernel_continuous hs hs1).comp (continuous_id.sub continuous_const))).div_const _
  have h2 := pow_lt_one₀ hr h1 (by decide : 2≠0)
  exact ⟨((phaseKernel_continuous hr h1).sub (cont (sq_nonneg r) h2 w.1)).add (cont hr h1 w.2),
    (cont hr h1 w.1).sub (cont (sq_nonneg r) h2 w.2)⟩

private theorem moment_add_sub (a : ℝ) (k : ℕ) (θ : ℝ) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    momentIntegral (f+g) a k θ=momentIntegral f a k θ+momentIntegral g a k θ ∧
      momentIntegral (f-g) a k θ=momentIntegral f a k θ-momentIntegral g a k θ := by
  have hw : Continuous (testWave (k+1) θ) := by fun_prop [testWave]
  simp only [momentIntegral,Pi.add_apply,Pi.sub_apply,mul_add,mul_sub,
    intervalIntegral.integral_add (f:=fun x => testWave (k+1) θ x*f x) (g:=fun x => testWave (k+1) θ x*g x) (μ:=volume) ((hw.mul hf).intervalIntegrable _ _) ((hw.mul hg).intervalIntegrable _ _),
    intervalIntegral.integral_sub (f:=fun x => testWave (k+1) θ x*f x) (g:=fun x => testWave (k+1) θ x*g x) (μ:=volume) ((hw.mul hf).intervalIntegrable _ _) ((hw.mul hg).intervalIntegrable _ _),
    add_div,sub_div,and_self]

private theorem moment_rows {d : ℕ} (N : ℝ) (q : Fin d → ℝ) {r : ℝ} (hr : 0≤r) (h1 : r<1) (a : ℝ) (k : ℕ) (θ : ℝ) :
    momentIntegral (fun t => (∑ i,phaseKernel r (t-q i))/N) a k θ=r^(k+1)*moment N q k θ := by
  have sum (x : ℝ) : testWave (k+1) θ x*((∑ i,phaseKernel r (x-q i))/N)=
      (∑ i,testWave (k+1) θ x*phaseKernel r (x-q i))/N := by rw [←Finset.mul_sum,mul_div_assoc]
  unfold momentIntegral moment
  simp_rw [sum]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_finsetSum]
  · simp_rw [kernel_fourier hr h1 k θ _ a]
    rw [←Finset.mul_sum]
    field_simp [pi_ne_zero]
  · intro i _
    apply Continuous.intervalIntegrable
    exact (by fun_prop [testWave] : Continuous (testWave (k+1) θ)).mul
      ((phaseKernel_continuous hr h1).comp (continuous_id.sub continuous_const))

theorem derivative_moments {m : ℕ} {r : ℝ} (hr : 0≤r) (h1 : r<1) (w : Roots m) (a : ℝ) (k : ℕ) (θ : ℝ) :
    let b := r^(k+1)
    let U := moment (3*m) w.1 k θ
    let V := moment (3*m) w.2 k θ
    momentIntegral (derivativeFirst r w) a k θ=b*cos θ-b^2*U+b*V ∧
      momentIntegral (derivativeSecond r w) a k θ=b*U-b^2*V := by
  let G {n : ℕ} (s : ℝ) (q : Fin n → ℝ) := fun t => (∑ i,phaseKernel s (t-q i))/(3*(m:ℝ))
  have con {n} {s : ℝ} (hs : 0≤s) (hs1 : s<1) (q : Fin n → ℝ) : Continuous (G s q) :=
    (continuous_finsetSum _ (fun i _ => (phaseKernel_continuous hs hs1).comp (continuous_id.sub continuous_const))).div_const _
  have sq := pow_lt_one₀ hr h1 (by decide : 2≠0)
  have K : momentIntegral (phaseKernel r) a k θ=r^(k+1)*cos θ := by
    have h := kernel_fourier hr h1 k θ 0 a
    simp only [sub_zero,testWave,mul_zero,zero_add] at h
    unfold momentIntegral testWave
    rw [h]; field_simp [pi_ne_zero]
  dsimp only
  change momentIntegral (phaseKernel r-G (r^2) w.1+G r w.2) a k θ=_ ∧
    momentIntegral (G r w.1-G (r^2) w.2) a k θ=_
  rw [(moment_add_sub a k θ ((phaseKernel_continuous hr h1).sub (con (sq_nonneg r) sq w.1))
    (con hr h1 w.2)).1,(moment_add_sub a k θ (phaseKernel_continuous hr h1) (con (sq_nonneg r) sq w.1)).2,
    (moment_add_sub a k θ (con hr h1 w.1) (con (sq_nonneg r) sq w.2)).2,K]
  simp only [G,moment_rows _ _ hr h1,moment_rows _ _ (sq_nonneg r) sq,←pow_mul]
  rw [Nat.mul_comm 2 (k+1)]
  trivial

end Baxter.XYZ.Honeycomb.Bethe
