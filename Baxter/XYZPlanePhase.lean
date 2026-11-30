/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZPlanePurity
import Baxter.XYZLocalPureFace

noncomputable section
open Matrix MeasureTheory
open scoped ComplexOrder
namespace Baxter.XYZ

theorem plane_zero_energy_mixture {k : ℕ} (hk : 0<k) (z : ℝ) (hz : 0<z) (hz' : z<1)
    (ω : InfiniteSpinState (Plane × Fin k)) (hω : InfiniteFrustrationFree ω z) :
    ∃ μ : ProbabilityMeasure FrequencySpace,
      (∀ᵐ p ∂(μ : Measure _), (∀ i, (conditionalSpin p i)*(conditionalSpin p i)=conditionalSpin p i) ∧
        localExpectation (siteTensor (conditionalSpin p)) (faceWordExcess z)=0) ∧
      ∀ n (f : Fin n ↪ (Plane × Fin k)) (s t : Word (Fin n)),
      ω.density f s t = ∫ p : FrequencySpace, ∏ i, conditionalSpin p (planeColour (f i).1) (s i) (t i)
        ∂(μ : Measure _) := by
  obtain ⟨μ,H⟩ := plane_density_mixture hk z hz hz' ω hω
  have pure := plane_conditionals_pure hk z hz hz' ω hω μ H
  refine ⟨μ,?_,H⟩
  let M := faceWordExcess z
  let P (p : FrequencySpace) := siteTensor (conditionalSpin p)
  let E (p : FrequencySpace) := localExpectation (P p) M
  have hm : M.PosSemidef := (physical_posSemidef z).submatrix _
  have cont (s t) : Continuous (fun p => P p s t) := by
    change Continuous (fun p : FrequencySpace => ∏ i, conditionalSpin p i (s i) (t i))
    exact continuous_finsetProd Finset.univ (fun i _ => conditional_continuous i (s i) (t i))
  have form (p) : E p=∑ s, ∑ t,P p s t*M t s := rfl
  have ce : Continuous E := by
    simp only [funext form]
    exact continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t _ => (cont s t).mul continuous_const
  have integr {g : FrequencySpace → ℂ} (hg : Continuous g) : Integrable g (μ : Measure _) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrep (s t) : ω.density (originSpins hk) s t = ∫ p, P p s t ∂(μ : Measure _) := by
    change ω.density (originSpins hk) s t = ∫ p, ∏ i, conditionalSpin p i (s i) (t i) ∂(μ : Measure _)
    simpa only [origin_colour] using H 3 (originSpins hk) s t
  have hint : ∫ p, E p ∂(μ : Measure _)=0 := by
    simp_rw [form]
    rw [integral_finsetSum]
    · calc
        _ = ∑ s, ∑ t, ω.density (originSpins hk) s t * M t s := by
          apply Finset.sum_congr rfl
          intro s _
          refine (integral_finsetSum (μ := (μ : Measure FrequencySpace)) (f := fun t p => P p s t * M t s) Finset.univ
            (fun t _ => integr ((cont s t).mul continuous_const))).trans ?_
          apply Finset.sum_congr rfl
          intro t _
          exact (integral_mul_const (M t s) (fun p => P p s t)).trans
            (congrArg (· * M t s) (hrep s t).symm)
        _ = 0 := plane_face_expectation hk z ω hω
    · exact fun s _ => integr (continuous_finsetSum _ fun t _ => (cont s t).mul continuous_const)
  have hnon : ∀ᵐ p ∂(μ : Measure _), 0≤E p := by
    filter_upwards [pure] with p hp
    exact expectation_nonneg (siteTensor_positive _ (fun i => (hp i).2)) hm
  have hr : ∫ p, (E p).re ∂(μ : Measure _)=0 := calc
    _ = (∫ p, E p ∂(μ : Measure _)).re := integral_re (integr ce)
    _ = 0 := by rw [hint]; rfl
  have ae := (integral_eq_zero_iff_of_nonneg_ae (hnon.mono fun p hp => (Complex.nonneg_iff.mp hp).1)
    (integr ce).re).mp hr
  filter_upwards [pure,hnon,ae] with p hp hpos he
  exact ⟨fun i => (hp i).1, Complex.ext he (Complex.nonneg_iff.mp hpos).2.symm⟩

end Baxter.XYZ
