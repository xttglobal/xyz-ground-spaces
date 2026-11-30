/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZQuantumMeasurements
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open Matrix MeasureTheory
open scoped ComplexOrder
namespace Baxter.XYZ

variable {I V O : Type*} [Fintype I] [DecidableEq I] [Fintype O]

def effectCombination (E : O → Matrix V V ℂ) (c : O → ℂ) := ∑ b, c b • E b

theorem siteTensor_combination (E : O → Matrix V V ℂ) (c : I → O → ℂ) :
    siteTensor (fun i => effectCombination E (c i)) =
      ∑ s : I → O, (∏ i, c i (s i)) • siteTensor (E ∘ s) := by
  ext x y
  simp only [siteTensor,effectCombination,Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Function.comp_apply]
  rw [Fintype.prod_sum (fun i o => c i o * E o (x i) (y i))]
  simp only [Finset.prod_mul_distrib]

variable [Fintype V] [DecidableEq V] [DecidableEq O] [Nonempty O]

/-- The same mixing measure evaluates arbitrary complex linear combinations of
the measured effects. Thus an informationally complete POVM determines every
finite tensor observable from these empirical word moments. -/
theorem SymmetricQuantumState.tomographic_mixture (Q : SymmetricQuantumState V)
    (E : O → Matrix V V ℂ) (hE : ∀ o, (E o).PosSemidef) (hI : ∑ o,E o=1) :
    ∃ μ : ProbabilityMeasure (stdSimplex ℝ O), ∀ (k : ℕ) (c : Fin k → O → ℂ),
      Q.eval k (siteTensor fun i => effectCombination E (c i)) =
        ∫ p : stdSimplex ℝ O, ∏ i, ∑ o, (p.val o : ℂ)*c i o ∂(μ : Measure _) := by
  obtain ⟨μ,hμ⟩ := Q.measurement_mixture E hE hI
  refine ⟨μ,fun k c => ?_⟩
  have obs (s : Fin k → O) :
      Q.eval k (siteTensor (E ∘ s)) =
        ∫ p : stdSimplex ℝ O, (ExchangeableLaw.wordMoment p.val s : ℂ) ∂(μ : Measure _) := by
    rw [integral_complex_ofReal,hμ]
    have h : 0≤Q.eval k (siteTensor (E ∘ s)) := Q.positive k _
      (siteTensor_positive (E ∘ s) (fun i => hE (s i)))
    exact Complex.ext rfl (by simpa using (Complex.nonneg_iff.mp h).2.symm)
  have expand (p : stdSimplex ℝ O) :
      (∏ i, ∑ o, (p.val o : ℂ)*c i o) =
      ∑ s : Fin k → O, (∏ i, c i (s i))*(ExchangeableLaw.wordMoment p.val s : ℂ) := by
    rw [Fintype.prod_sum (fun i o => (p.val o : ℂ)*c i o)]
    simp only [Finset.prod_mul_distrib,ExchangeableLaw.wordMoment,Complex.ofReal_prod,mul_comm]
  simp_rw [expand]
  rw [siteTensor_combination,map_sum,integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro s _
    simp only [map_smul,smul_eq_mul,obs,integral_const_mul]
  · intro s _
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    apply continuous_const.mul
    exact Complex.continuous_ofReal.comp (continuous_finsetProd _ fun i _ =>
      (continuous_apply (s i)).comp continuous_subtype_val)

end Baxter.XYZ
