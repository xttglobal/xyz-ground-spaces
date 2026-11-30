/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootLogSeries
import Baxter.XYZColourRootResidual
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

noncomputable section
open Filter
open scoped Topology ContDiff
namespace Baxter.XYZ.Honeycomb.Bethe

private theorem analytic_phase_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {r t : E → ℝ} (hr : AnalyticAt ℝ r x) (ht : AnalyticAt ℝ t x)
    (h1 : |r x|<1) : AnalyticAt ℝ (fun p => rootPhase (r p) (t p)) x := by
  have angle : AnalyticAt ℝ (fun p => circleValue (t p)) x := by
    unfold circleValue
    apply analyticAt_cexp.restrictScalars.comp
    exact (analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp ht)).mul analyticAt_const
  let G (p : E) := 1-(r p:ℂ)*circleValue (t p)
  have Ga : AnalyticAt ℝ G x := analyticAt_const.sub (((Complex.ofRealCLM.analyticAt _).comp hr).mul angle)
  have slit : G x∈Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    have b := Complex.re_le_norm ((r x:ℂ)*circleValue (t x))
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,circle_norm,mul_one] at b
    change 0<1-((r x:ℂ)*circleValue (t x)).re
    linarith
  have L := (Complex.imCLM.analyticAt _).comp ((analyticAt_clog slit).restrictScalars.comp Ga)
  apply ((analyticAt_const (v:=(2:ℝ))).mul (ht.add L.neg)).congr
  filter_upwards [hr.continuousAt.abs.eventually_lt_const h1] with p hp
  simp [rootPhase,phaseCorrection_log_abs hp,G]

theorem rootResidual_analytic_abs {m : ℕ} (r : ℝ) (w : Roots m) (h1 : |r|<1) :
    AnalyticAt ℝ (Function.uncurry (rootResidual (m:=m))) (r,w) := by
  let E := ℝ × Roots m
  have R : AnalyticAt ℝ (Prod.fst : E → ℝ) (r,w) := (ContinuousLinearMap.fst ℝ ℝ (Roots m)).analyticAt _
  have sq1 : |r^2|<1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) h1 (by decide)
  have X (i : Fin (2*m)) : AnalyticAt ℝ (fun p : E => p.2.1 i) (r,w) := by
    apply ContDiffAt.analyticAt; fun_prop
  have Y (i : Fin m) : AnalyticAt ℝ (fun p : E => p.2.2 i) (r,w) := by
    apply ContDiffAt.analyticAt; fun_prop
  apply AnalyticAt.prod <;> apply AnalyticAt.pi
  · intro i
    unfold countFirst
    apply AnalyticAt.sub _ analyticAt_const
    apply AnalyticAt.div_const
    apply AnalyticAt.add
    · apply AnalyticAt.sub
      · exact analyticAt_const.mul (analytic_phase_comp R (X i) h1)
      · exact Finset.analyticAt_fun_sum _ (fun j _ => analytic_phase_comp (R.pow 2) ((X i).sub (X j)) sq1)
    · exact Finset.analyticAt_fun_sum _ (fun j _ => analytic_phase_comp R ((X i).sub (Y j)) h1)
  · intro i
    unfold countSecond
    apply AnalyticAt.sub _ analyticAt_const
    apply AnalyticAt.div_const
    apply AnalyticAt.sub
    · exact Finset.analyticAt_fun_sum _ (fun j _ => analytic_phase_comp R ((Y i).sub (X j)) h1)
    · exact Finset.analyticAt_fun_sum _ (fun j _ => analytic_phase_comp (R.pow 2) ((Y i).sub (Y j)) sq1)

theorem rootResidual_partial {m : ℕ} (r : ℝ) (w : Roots m) (h1 : |r|<1) :
    fderiv ℝ (rootResidual r) w=fderiv ℝ (Function.uncurry (rootResidual (m:=m))) (r,w) ∘L
      ContinuousLinearMap.inr ℝ ℝ (Roots m) :=
  (((rootResidual_analytic_abs r w h1).differentiableAt.hasFDerivAt).comp w
    (hasFDerivAt_prodMk_right r w)).fderiv

theorem analytic_regular_roots {m : ℕ} (hm : 0<m) (w : ℝ → Roots m) {r : ℝ} (h0 : 0<r) (h1 : r<1)
    (cont : ContinuousAt w r)
    (eqs : ∀ᶠ t in 𝓝 r,RealRootEquations t (w t))
    (inv : (fderiv ℝ (rootResidual r) (w r)).IsInvertible) : AnalyticAt ℝ w r := by
  have h1abs : |r|<1 := by simpa [abs_of_pos h0] using h1
  rw [rootResidual_partial r (w r) h1abs] at inv
  apply analytic_implicit_curve _ _ _ cont (rootResidual_analytic_abs r (w r) h1abs) inv
  filter_upwards [eqs] with t ht
  exact ((zero_rootResidual_iff hm t _).mpr ht).trans ((zero_rootResidual_iff hm r _).mpr eqs.self_of_nhds).symm

end Baxter.XYZ.Honeycomb.Bethe

