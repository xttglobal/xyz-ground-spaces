/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.ConditionalProbability

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Baxter.XYZ

variable {A : Type*} [MeasurableSpace A]

def ExtremeProbability (μ : ProbabilityMeasure A) : Prop :=
  ∀ (ν τ : ProbabilityMeasure A) (a b : ℝ≥0∞), a≠0 → b≠0 → a+b=1 →
    (μ : Measure A)=a • (ν : Measure A)+b • (τ : Measure A) → ν=μ

theorem split_support {μ ν τ : ProbabilityMeasure A} {a b : ℝ≥0∞} (ha : a≠0) (hb : b≠0)
    (H : (μ : Measure A)=a • (ν : Measure A)+b • (τ : Measure A)) {P : A → Prop}
    (hs : ∀ᵐ x ∂(μ : Measure _), P x) :
    (∀ᵐ x ∂(ν : Measure _), P x) ∧ (∀ᵐ x ∂(τ : Measure _), P x) := by
  rwa [H,ae_add_measure_iff,Measure.ae_ennreal_smul_measure_iff ha,Measure.ae_ennreal_smul_measure_iff hb] at hs

theorem extreme_probability_iff_dirac [StandardBorelSpace A] (μ : ProbabilityMeasure A) :
    ExtremeProbability μ ↔ ∃ x : A,(μ : Measure A)=Measure.dirac x := by
  constructor
  · intro H
    let M : Measure A := μ
    haveI : IsZeroOneMeasure M := by
      constructor
      intro s hs
      by_cases he : M s=0
      · exact Or.inl he
      apply Or.inr
      have hu : M s + M sᶜ=1 := (measure_add_measure_compl hs).trans (measure_univ (μ:=M))
      by_cases hc : M sᶜ=0
      · simpa only [hc,add_zero] using hu
      let ν : ProbabilityMeasure A := ⟨cond M s,cond_isProbabilityMeasure he⟩
      let τ : ProbabilityMeasure A := ⟨cond M sᶜ,cond_isProbabilityMeasure hc⟩
      have dec : M=M s • (ν : Measure A)+M sᶜ • (τ : Measure A) := by
        ext t ht
        change M t=M s*(cond M s) t+M sᶜ*(cond M sᶜ) t
        simpa only [mul_comm] using
          (cond_add_cond_compl_eq (t:=t) hs M).symm
      have same := H ν τ (M s) (M sᶜ) he hc hu dec
      have one : (ν : Measure A) s=1 := cond_apply_self he (measure_ne_top M s)
      simpa only [same] using one
    exact IsZeroOneMeasure.exists_eq_dirac (μ:=M)
  · rintro ⟨x,hx⟩ ν τ a b ha hb _ he
    have hμ : ∀ᵐ y ∂(μ : Measure A), y=x := by rw [hx,ae_dirac_eq]; rfl
    have hν : (id : A → A) =ᵐ[(ν : Measure A)] (fun _ => x) := (split_support ha hb he hμ).1
    apply ProbabilityMeasure.toMeasure_injective
    rw [hx]
    simpa only [Measure.map_id,Measure.map_const,measure_univ,one_smul] using Measure.map_congr hν

end Baxter.XYZ
