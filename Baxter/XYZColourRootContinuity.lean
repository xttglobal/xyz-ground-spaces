/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootFixed
import Mathlib.Analysis.Normed.Group.FunctionSeries

noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real Filter
open scoped Topology NNReal

/-- Uniform convergence of the winding correction for all real rapidities
when the deformation lies in a compact interval in the massive phase. -/
theorem phase_parameter_continuous {A : Type*} [TopologicalSpace A] {R : ℝ} (hR : 0≤R) (hR1 : R<1)
    (s t : A → ℝ) (hs : Continuous s) (ht : Continuous t) (bounds : ∀ x,0≤s x ∧ s x≤R) :
    Continuous (fun x => phaseCorrection (s x) (t x)) := by
  apply continuous_tsum (u:=fun j : ℕ => R^j*R)
  · intro j; unfold phaseTerm; fun_prop
  · exact (summable_geometric_of_lt_one hR hR1).mul_right R
  · intro j x
    simpa only [Real.norm_eq_abs,←pow_succ] using
      (phase_term_bound (bounds x).1 (t x) j).trans (pow_le_pow_left₀ (bounds x).1 (bounds x).2 _)

abbrev SmallDeformation := Set.Icc (0:ℝ) (1/17)

theorem update_parameter_continuous {m : ℕ} (w : Roots m) :
    Continuous (fun r : SmallDeformation => updateRoots r.val w) := by
  have phase (a : ℝ) : Continuous (fun r : SmallDeformation => phaseCorrection r.val a) :=
    phase_parameter_continuous (R:=1/17) (by norm_num) (by norm_num) _ _ continuous_subtype_val continuous_const
      (fun r => r.property)
  have square (a : ℝ) : Continuous (fun r : SmallDeformation => phaseCorrection (r.val^2) a) :=
    phase_parameter_continuous (R:=1/17) (by norm_num) (by norm_num) _ _ (continuous_subtype_val.pow 2)
      continuous_const (fun r => ⟨sq_nonneg _,by
        have nonneg := r.property.1
        have bound := r.property.2
        have H : 0≤1-r.val := by linarith
        nlinarith [mul_nonneg nonneg H]⟩)
  apply Continuous.prodMk <;> apply continuous_pi <;> intro i
  · change Continuous (fun (r : SmallDeformation) => center i-3/2*phaseCorrection r.val (w.1 i)+_-_)
    unfold rootMean
    fun_prop (disch := first | apply phase | apply square)
  · change Continuous (fun (r : SmallDeformation) => center i-2*_+_)
    unfold rootMean
    fun_prop (disch := first | apply phase | apply square)

theorem crystalBranch_continuous {m : ℕ} (hm : 0<m) :
    Continuous (fun r : SmallDeformation => crystalBranch hm r.property.1 r.property.2) := by
  rw [continuous_iff_continuousAt]
  intro s
  let w := crystalBranch hm s.property.1 s.property.2
  have h := (update_parameter_continuous w).continuousAt (x:=s)
  have lim : Tendsto (fun r : SmallDeformation => dist w (updateRoots r.val w)) (𝓝 s) (𝓝 0) := by
    have H := (tendsto_const_nhds (x:=w)).dist h.tendsto
    rwa [show updateRoots s.val w=w from crystalBranch_fixed hm s.property.1 s.property.2,dist_self] at H
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ (by simpa only [zero_div] using lim.div_const (1-(3/4:ℝ)))
  intro r
  rw [dist_comm]
  exact (update_contracts hm r.property.1 r.property.2).dist_fixedPoint_le w

end Baxter.XYZ.Honeycomb.Bethe
