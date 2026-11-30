/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootPhase
import Mathlib.Analysis.Calculus.SmoothSeries

noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real

def phaseKernel (r t : ℝ) := 1+2*∑' j : ℕ,r^(j+1)*cos (2*((j:ℝ)+1)*t)

theorem rootPhase_derivative {r : ℝ} (hr : 0≤r) (h1 : r<1) (t : ℝ) :
    HasDerivAt (rootPhase r) (2*phaseKernel r t) t := by
  let f (j : ℕ) (x : ℝ) := 2*(r^(j+1)*cos (2*((j:ℝ)+1)*x))
  have der (j : ℕ) (x : ℝ) : HasDerivAt (phaseTerm r · j) (f j x) x := by
    have e : f j x=r^(j+1)/((j:ℝ)+1)*(cos (2*((j:ℝ)+1)*x)*(2*((j:ℝ)+1)*1)) := by
      dsimp [f]; field_simp
    rw [e]
    exact ((hasDerivAt_id x).const_mul (2*((j:ℝ)+1))).sin.const_mul (r^(j+1)/((j:ℝ)+1))
  have bound (j : ℕ) (x : ℝ) : ‖f j x‖≤r^j*(2*r) := by
    dsimp only [f]
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
      abs_of_nonneg (pow_nonneg hr _)]
    calc
      _≤2*(r^(j+1)*1) := by gcongr; exact abs_cos_le_one _
      _=_ := by rw [pow_succ]; ring
  have D := hasDerivAt_tsum ((summable_geometric_of_lt_one hr h1).mul_right (2*r)) der bound
    (phase_term_summable hr h1 0) t
  have H := ((hasDerivAt_id t).add D).const_mul 2
  change HasDerivAt (fun x => 2*(x+∑' j,phaseTerm r x j)) _ t
  simpa only [Pi.add_apply,id_eq,phaseKernel,f,tsum_mul_left] using H

end Baxter.XYZ.Honeycomb.Bethe
