/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZExchangeableSampling
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.Convex.StdSimplex

noncomputable section
open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction
namespace Baxter.XYZ.ExchangeableLaw
variable {D : Type*} [Fintype D] [DecidableEq D]

private theorem factorial_ratio (k : ℕ) :
    Tendsto (fun n : ℕ => (n.descFactorial k : ℝ)/(n:ℝ)^k) atTop (𝓝 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hk := (tendsto_const_nhds (x:=(k:ℝ))).div_atTop hn
    have H := (tendsto_const_nhds (x:=(1:ℝ))).sub hk
    apply (show Tendsto (fun n : ℕ => (1-(k:ℝ)/n)*(n.descFactorial k/(n:ℝ)^k)) atTop
      (𝓝 1) by simpa using H.mul ih).congr'
    filter_upwards [eventually_ge_atTop (k+1)] with n h
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega), pow_succ]
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp

variable (P : ExchangeableLaw D)

theorem moments_tendsto {k : ℕ} (s : Fin k → D) :
    Tendsto (fun n => ∑ t, P.weight n t * wordMoment (empirical t) s) atTop
      (𝓝 (P.weight k s)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun n : ℕ => 1-(n.descFactorial k : ℝ)/(n:ℝ)^k) atTop (𝓝 0) by
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (factorial_ratio k))
  · exact Eventually.of_forall fun _ => dist_nonneg
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact P.moment_error hn s

private def empiricalPoint {n : ℕ} (t : Fin (n+1) → D) : stdSimplex ℝ D :=
  ⟨empirical t,fun a => by unfold empirical; positivity,
   by
     simp only [empirical,← Finset.sum_div]
     rw [Finset.sum_comm]
     simp
     positivity⟩

private def atomLaw (n : ℕ) : ProbabilityMeasure (stdSimplex ℝ D) := by
  let μ (t : Fin (n+1) → D) := ENNReal.ofReal (P.weight (n+1) t) • Measure.dirac (empiricalPoint t)
  refine ⟨∑ t, μ t,⟨?_⟩⟩
  rw [Measure.finsetSum_apply]
  simp only [μ,Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => P.nonneg _ t),P.total, ENNReal.ofReal_one]

private def momentFunction {k : ℕ} (s : Fin k → D) : (stdSimplex ℝ D) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun p => wordMoment p.val s,by exact continuous_finsetProd _ (fun i _ => (continuous_apply (s i)).comp continuous_subtype_val)⟩

private theorem atom_integral (n : ℕ) (f : (stdSimplex ℝ D) →ᵇ ℝ) :
    ∫ p, f p ∂(P.atomLaw n : Measure (stdSimplex ℝ D)) =
      ∑ t, P.weight (n+1) t * f (empiricalPoint t) := by
  change ∫ p, f p ∂(∑ t, ENNReal.ofReal (P.weight (n+1) t) • Measure.dirac (empiricalPoint t)) = _
  rw [integral_finsetSum_measure]
  · simp [integral_smul_measure, ENNReal.toReal_ofReal (P.nonneg _ _)]
  · intro t _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Finite-alphabet de Finetti representation on the probability simplex.
Every finite joint distribution is obtained by integrating product probabilities. -/
theorem classical_mixture [Nonempty D] :
    ∃ μ : ProbabilityMeasure (stdSimplex ℝ D), ∀ (k : ℕ) (s : Fin k → D),
      (∫ p : stdSimplex ℝ D, wordMoment p.val s ∂(μ : Measure _)) = P.weight k s := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let μ := (U.map P.atomLaw).lim
  have hμ : Tendsto P.atomLaw (U : Filter ℕ) (𝓝 μ) := (U.map P.atomLaw).le_nhds_lim
  refine ⟨μ,fun k s => ?_⟩
  apply tendsto_nhds_unique ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ)
    (momentFunction s))
  have H := (P.moments_tendsto s).comp (tendsto_add_atTop_nat 1)
  simp only [P.atom_integral]
  exact H.mono_left (Ultrafilter.of_le _)

end Baxter.XYZ.ExchangeableLaw
