/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZExchangeableSampling
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

noncomputable section
open MeasureTheory BoundedContinuousFunction
open scoped BoundedContinuousFunction
namespace Baxter.XYZ.ExchangeableLaw
variable {D : Type*} [Fintype D]

private def testWord {k : ℕ} (s : Fin k → D) : stdSimplex ℝ D →ᵇ ℝ :=
  mkOfCompact ⟨fun p => wordMoment p.val s,
    continuous_finsetProd _ (fun i _ => (continuous_apply (s i)).comp continuous_subtype_val)⟩

/-- Products of coordinate functions amount to concatenation of words. -/
private def words (D : Type*) [Fintype D] : Submonoid (stdSimplex ℝ D →ᵇ ℝ) where
  carrier := {f | ∃ (k : ℕ) (s : Fin k → D), testWord s = f}
  one_mem' := by
    refine ⟨0, Fin.elim0, ?_⟩
    ext p
    simp [testWord, wordMoment]
  mul_mem' := by
    rintro f g ⟨k, s, rfl⟩ ⟨l, t, rfl⟩
    refine ⟨k+l, Fin.append s t, ?_⟩
    ext p
    change (∏ i, p.val (Fin.append s t i)) = (∏ i, p.val (s i)) * (∏ i, p.val (t i))
    rw [Fin.prod_univ_add]
    simp

private def wordAlgebra (D : Type*) [Fintype D] : StarSubalgebra ℝ (stdSimplex ℝ D →ᵇ ℝ) :=
  { Algebra.adjoin ℝ (words D : Set (stdSimplex ℝ D →ᵇ ℝ)) with
    star_mem' := by
      intro a ha
      have e : star a = a := DFunLike.ext _ _ fun _ => rfl
      rwa [e] }

/-- The complete family of finite-word probabilities determines its mixing measure. -/
theorem eq_of_word_moments (μ ν : Measure (stdSimplex ℝ D))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ k (s : Fin k → D), (∫ p, wordMoment p.val s ∂μ) = ∫ p, wordMoment p.val s ∂ν) :
    μ = ν := by
  classical
  apply ext_of_forall_mem_subalgebra_integral_eq_of_pseudoEMetric_complete_countable (A := wordAlgebra D)
  · intro p q hpq
    obtain ⟨a, ha⟩ : ∃ a, p.val a ≠ q.val a := by
      by_contra! he
      exact hpq (Subtype.ext (funext he))
    let f := testWord (fun _ : Fin 1 => a)
    have hf : f ∈ wordAlgebra D := Algebra.subset_adjoin
      (show f ∈ words D from ⟨1, fun _ => a, rfl⟩)
    refine ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, ?_⟩
    simpa [f, testWord, wordMoment] using ha
  · intro f hf
    change f ∈ (Algebra.adjoin ℝ (words D : Set _)).toSubmodule at hf
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq] at hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨k,s,rfl⟩ := hf
      exact h k s
    | zero => simp
    | add f g hf hg h₁ h₂ =>
      simp only [BoundedContinuousFunction.add_apply]
      rw [integral_add (f.integrable μ) (g.integrable μ),
        integral_add (f.integrable ν) (g.integrable ν), h₁, h₂]
    | smul r f hf h₁ =>
      simp only [BoundedContinuousFunction.smul_apply, smul_eq_mul, integral_const_mul, h₁]

/-- Localizing an identity by every word proves equality of its two nonnegative,
integrable densities at almost every conditional probability vector. -/
theorem densities_eq_of_word_moments (μ : Measure (stdSimplex ℝ D)) [IsFiniteMeasure μ]
    {f g : stdSimplex ℝ D → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf₀ : ∀ᵐ p ∂μ, 0 ≤ f p) (hg₀ : ∀ᵐ p ∂μ, 0 ≤ g p)
    (h : ∀ k (s : Fin k → D), (∫ p, f p * wordMoment p.val s ∂μ) =
      ∫ p, g p * wordMoment p.val s ∂μ) : f =ᵐ[μ] g := by
  have lift (d : stdSimplex ℝ D → ℝ) (hd : Integrable d μ) (hd₀ : ∀ᵐ p ∂μ, 0 ≤ d p)
      (v : stdSimplex ℝ D → ℝ) :
      (∫ p, v p ∂μ.withDensity (fun p => ENNReal.ofReal (d p))) = ∫ p, d p * v p ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hd.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) v]
    apply integral_congr_ae
    filter_upwards [hd₀] with p hp
    simp [ENNReal.toReal_ofReal hp]
  haveI := isFiniteMeasure_withDensity_ofReal hf.2
  haveI := isFiniteMeasure_withDensity_ofReal hg.2
  have he := eq_of_word_moments (μ.withDensity fun p => ENNReal.ofReal (f p))
    (μ.withDensity fun p => ENNReal.ofReal (g p)) (fun k s => by
      rw [lift f hf hf₀, lift g hg hg₀, h k s])
  have hae := (withDensity_eq_iff_of_sigmaFinite hf.aemeasurable.ennreal_ofReal
    hg.aemeasurable.ennreal_ofReal).mp he
  filter_upwards [hae, hf₀, hg₀] with p hp hfp hgp
  simpa [ENNReal.toReal_ofReal hfp, ENNReal.toReal_ofReal hgp] using congrArg ENNReal.toReal hp

end Baxter.XYZ.ExchangeableLaw
