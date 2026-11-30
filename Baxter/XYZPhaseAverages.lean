/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZPhaseTopology
import Baxter.XYZPlaneProducts
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.SpecificCodomains.Pi

noncomputable section
open Matrix MeasureTheory
open scoped ComplexOrder
namespace Baxter.XYZ

variable {I : Type*} [Fintype I] [DecidableEq I]

def phaseTensor (c : I → Fin 3) (D : ConditionalTriple) := siteTensor (D.val ∘ c)

omit [DecidableEq I] in
theorem phaseTensor_entry (c : I → Fin 3) (s t : Word I) :
    Continuous (fun D : ConditionalTriple => phaseTensor c D s t) := by
  change Continuous (fun D : ConditionalTriple => ∏ i,D.val (c i) (s i) (t i))
  exact continuous_finsetProd _ fun i _ => continuous_phase_entry (c i) (s i) (t i)

def phaseAverage (μ : ProbabilityMeasure ConditionalTriple) (c : I → Fin 3) : Matrix (Word I) (Word I) ℂ :=
  Matrix.of fun s t => ∫ D,phaseTensor c D s t ∂(μ : Measure ConditionalTriple)

private theorem cont_integrable {g : ConditionalTriple → ℂ} (hg : Continuous g) (μ : ProbabilityMeasure ConditionalTriple) :
    Integrable g (μ : Measure ConditionalTriple) := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem phaseAverage_positive (z : ℝ) (μ : ProbabilityMeasure ConditionalTriple)
    (hμ : ∀ᵐ D ∂(μ : Measure ConditionalTriple), IsPhaseDensity z D.val) (c : I → Fin 3) :
    (phaseAverage μ c).PosSemidef := by
  have hp : ∀ᵐ D ∂(μ : Measure ConditionalTriple), (phaseTensor c D).PosSemidef :=
    hμ.mono fun D hD => siteTensor_positive _ (fun i => phase_positive hD (c i))
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
  · ext s t
    change (starRingEnd ℂ) (∫ D,phaseTensor c D t s ∂(μ : Measure ConditionalTriple))=_
    rw [← integral_conj]
    exact integral_congr_ae (hp.mono fun D hD => hD.isHermitian.apply _ _)
  · intro x
    let q (D : ConditionalTriple) := star x ⬝ᵥ (phaseTensor c D *ᵥ x)
    have H (D) : q D=∑ s,star (x s)*(∑ t,phaseTensor c D s t*x t) := rfl
    have C (s) : Continuous (fun D => ∑ t,phaseTensor c D s t*x t) :=
      continuous_finsetSum _ fun t _ => (phaseTensor_entry c s t).mul continuous_const
    have E : (∫ D,q D ∂(μ : Measure ConditionalTriple))=star x ⬝ᵥ (phaseAverage μ c *ᵥ x) := by
      simp_rw [H]
      refine (integral_finsetSum (f:=fun s D => star (x s)*(∑ t,phaseTensor c D s t*x t))
        Finset.univ (fun s _ => cont_integrable (continuous_const.mul (C s)) μ)).trans ?_
      change _ = ∑ s,star (x s)*(∑ t, phaseAverage μ c s t*x t)
      apply Finset.sum_congr rfl
      intro s _
      refine (integral_const_mul (star (x s)) (fun D => ∑ t,phaseTensor c D s t*x t)).trans
        (congrArg (star (x s) * ·) ?_)
      refine (integral_finsetSum (f:=fun t D => phaseTensor c D s t*x t) Finset.univ
        (fun t _ => cont_integrable ((phaseTensor_entry c s t).mul continuous_const) μ)).trans ?_
      exact Finset.sum_congr rfl fun t _ => integral_mul_const (x t) (fun D => phaseTensor c D s t)
    rw [← E]
    exact integral_nonneg_of_ae (hp.mono fun D hD => hD.dotProduct_mulVec_nonneg x)

theorem phaseAverage_trace (z : ℝ) (μ : ProbabilityMeasure ConditionalTriple)
    (hμ : ∀ᵐ D ∂(μ : Measure ConditionalTriple), IsPhaseDensity z D.val) (c : I → Fin 3) :
    (phaseAverage μ c).trace=1 := by
  change (∑ s, ∫ D,phaseTensor c D s s ∂(μ : Measure ConditionalTriple))=1
  rw [← integral_finsetSum _ (fun s _ => cont_integrable (phaseTensor_entry c s s) μ)]
  calc _ = ∫ _ : ConditionalTriple, (1 : ℂ) ∂(μ : Measure ConditionalTriple) := by
         apply integral_congr_ae
         filter_upwards [hμ] with D hD
         change (siteTensor (D.val ∘ c)).trace=1
         simp [tensor_trace,Function.comp_apply,phase_trace hD]
       _ = _ := by simp

omit [DecidableEq I] in
theorem phaseAverage_partial {J : Type*} [Fintype J] [DecidableEq J] (e : I ↪ J)
    (z : ℝ) (μ : ProbabilityMeasure ConditionalTriple) (hμ : ∀ᵐ D ∂(μ : Measure ConditionalTriple), IsPhaseDensity z D.val)
    (c : J → Fin 3) : partialDensity e (phaseAverage μ c)=phaseAverage μ (c ∘ e) := by
  classical
  ext a b
  simp only [partialDensity,spectatorSum,Matrix.of_apply,phaseAverage]
  rw [← integral_finsetSum _ (fun t _ => cont_integrable (phaseTensor_entry c _ _) μ)]
  apply integral_congr_ae
  filter_upwards [hμ] with D hD
  exact congrFun (congrFun (partial_tensor e (D.val ∘ c) (fun j => phase_trace hD (c j))) a) b

theorem phaseAverage_column (μ : ProbabilityMeasure ConditionalTriple) (c : I → Fin 3)
    (t : Word I) (K : Submodule ℂ (Word I → ℂ))
    (hK : ∀ᵐ D ∂(μ : Measure ConditionalTriple), (fun s => phaseTensor c D s t)∈K) :
    (fun s => phaseAverage μ c s t)∈K := by
  let F (D : ConditionalTriple) (s : Word I) := phaseTensor c D s t
  have hi (s) : Integrable (fun D => F D s) (μ : Measure ConditionalTriple) := cont_integrable (phaseTensor_entry c s t) μ
  have eq : (fun s => phaseAverage μ c s t)=∫ D,F D ∂(μ : Measure ConditionalTriple) := by
    funext s
    exact (eval_integral hi s).symm
  rw [eq]
  exact (K.restrictScalars ℝ).convex.integral_mem K.closed_of_finiteDimensional hK (Integrable.of_eval hi)

def mixedSpinState {A : Type} (z : ℝ) (μ : ProbabilityMeasure ConditionalTriple)
    (hμ : ∀ᵐ D ∂(μ : Measure ConditionalTriple), IsPhaseDensity z D.val) (c : A → Fin 3) : InfiniteSpinState A where
  density f := phaseAverage μ (c ∘ f)
  positive _ := phaseAverage_positive z μ hμ _
  normalized _ := phaseAverage_trace z μ hμ _
  consistent f e := (phaseAverage_partial e z μ hμ (c ∘ f)).symm

theorem mixedPlane_frustrationFree (k : ℕ) (z : ℝ) (μ : ProbabilityMeasure ConditionalTriple)
    (hμ : ∀ᵐ D ∂(μ : Measure ConditionalTriple), IsPhaseDensity z D.val) :
    InfiniteFrustrationFree (mixedSpinState z μ hμ (fun v : Plane × Fin k => planeColour v.1)) z := by
  intro R t
  let c := (fun v : Plane × Fin k => planeColour v.1) ∘ patchSites R k
  apply (mem_planeLocalSpace _ _ _).mp
  change (fun s => phaseAverage μ c s t)∈planeLocalSpace R z
  apply phaseAverage_column μ c t (planeLocalSpace R z)
  filter_upwards [hμ] with D hD
  exact (mem_planeLocalSpace _ _ _).mpr (coherentPlane_frustrationFree k z D.val hD R t)

end Baxter.XYZ
