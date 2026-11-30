/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZSeparatedMixture

noncomputable section
open Matrix MeasureTheory
namespace Baxter.XYZ

abbrev FrequencySpace := stdSimplex ℝ CellOutcome

theorem conditional_continuous (c : Fin 3) (i j : Bool) :
    Continuous (fun p : FrequencySpace => conditionalSpin p c i j) := by
  simp only [conditionalSpin,reconstructDensity,Matrix.sum_apply,Matrix.smul_apply,
    colourMarginal,smul_eq_mul]
  apply continuous_finsetSum
  intro o _
  apply Continuous.mul _ continuous_const
  apply Complex.continuous_ofReal.comp
  apply continuous_finsetSum
  intro s _
  by_cases h : s c=o
  · simp only [if_pos h]
    exact (continuous_apply s).comp (continuous_subtype_val : Continuous (fun p : FrequencySpace => p.val))
  · simp only [if_neg h]
    exact continuous_const

end Baxter.XYZ
