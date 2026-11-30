/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

noncomputable section
open Filter Real
open scoped Topology
namespace Baxter.XYZ

/-- Log of Baxter's product up to p=n+1, in vertex normalization. -/
def baxterLogProduct (n : ℕ) : ℝ := (1/2:ℝ) * ∑ j ∈ Finset.range (n+1),
  log ((3*(j:ℝ)+2)^2/((3*j+1)*(3*j+3)))

private theorem log_product_term (j : ℕ) :
    log ((3*(j:ℝ)+2)^2/((3*j+1)*(3*j+3))) =
      2*log ((2/3:ℝ)+j)-log ((1/3:ℝ)+j)-log (1+(j:ℝ)) := by
  have E : (3*(j:ℝ)+2)^2/((3*j+1)*(3*j+3)) =
      (2/3+j)^2/((1/3+j)*(1+j)) := by field_simp; ring
  rw [E,log_div (by positivity) (by positivity),log_pow,log_mul (by positivity) (by positivity)]
  ring

/-- The proposed per-vertex entropy constant has a convergent product,
whose limit can be evaluated independently of the colouring count. -/
theorem baxter_log_product_limit : Tendsto baxterLogProduct atTop
    (𝓝 ((log (Gamma (1/3))-2*log (Gamma (2/3)))/2)) := by
  have h₁ := Real.BohrMollerup.tendsto_log_gamma (show (0:ℝ)<1/3 by norm_num)
  have h₂ := Real.BohrMollerup.tendsto_log_gamma (show (0:ℝ)<2/3 by norm_num)
  have h₃ := Real.BohrMollerup.tendsto_log_gamma (show (0:ℝ)<1 by norm_num)
  have H := ((h₁.add h₃).sub (h₂.const_mul 2)).const_mul (1/2:ℝ)
  have term (n) : (1/2:ℝ)*((Real.BohrMollerup.logGammaSeq (1/3) n+
      Real.BohrMollerup.logGammaSeq 1 n)-2*Real.BohrMollerup.logGammaSeq (2/3) n) =
      baxterLogProduct n := by
    simp only [baxterLogProduct,log_product_term,Finset.sum_sub_distrib,← Finset.mul_sum,
      Real.BohrMollerup.logGammaSeq]
    ring
  convert H.congr (fun n => term n) using 2
  rw [Gamma_one,log_one]
  ring

end Baxter.XYZ
