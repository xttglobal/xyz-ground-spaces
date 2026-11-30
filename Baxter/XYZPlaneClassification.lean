/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZPhaseMeasure
import Baxter.XYZPlanePhase

noncomputable section
open Matrix MeasureTheory
open scoped ComplexOrder
namespace Baxter.XYZ

/-- Every ordered finite density matrix of the physical state is the integral
of the corresponding tensor product in the three colour classes. -/
def RepresentsPlane {k : ℕ} (ω : InfiniteSpinState (Plane × Fin k)) (μ : ProbabilityMeasure ConditionalTriple) :=
  ∀ n (f : Fin n ↪ (Plane × Fin k)) (s t : Word (Fin n)), ω.density f s t =
    ∫ D, ∏ i,D.val (planeColour (f i).1) (s i) (t i) ∂(μ : Measure ConditionalTriple)

private def reconstructTriple (p : FrequencySpace) : ConditionalTriple :=
  ⟨conditionalSpin p,p,rfl⟩

private theorem reconstructTriple_continuous : Continuous reconstructTriple :=
  continuous_conditionals.subtype_mk _

private theorem triple_entry (c : Fin 3) (s t : Bool) :
    Continuous (fun D : ConditionalTriple => D.val c s t) :=
  continuous_phase_entry c s t

private theorem zero_energy_closed (z : ℝ) : IsClosed {D : ConditionalTriple |
    (∀ i, D.val i*D.val i=D.val i) ∧ localExpectation (siteTensor D.val) (faceWordExcess z)=0} := by
  apply IsClosed.inter
  · change IsClosed {D : ConditionalTriple | ∀ i, D.val i*D.val i=D.val i}
    rw [show {D : ConditionalTriple | ∀ i,D.val i*D.val i=D.val i} =
        ⋂ i, {D : ConditionalTriple | D.val i*D.val i=D.val i} by
      ext D
      simp only [Set.mem_setOf_eq,Set.mem_iInter]]
    apply isClosed_iInter
    intro i
    apply isClosed_eq _ ((continuous_apply i).comp continuous_subtype_val)
    apply continuous_pi
    intro s
    apply continuous_pi
    intro t
    change Continuous (fun D : ConditionalTriple => ∑ b, D.val i s b * D.val i b t)
    exact continuous_finsetSum Finset.univ fun b _ => (triple_entry i s b).mul (triple_entry i b t)
  · apply isClosed_eq _ continuous_const
    change Continuous (fun D : ConditionalTriple =>
      ∑ s,∑ t,(∏ i,D.val i (s i) (t i))*faceWordExcess z t s)
    exact continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t _ =>
      (continuous_finsetProd _ fun i _ => triple_entry i (s i) (t i)).mul continuous_const

theorem plane_measure_unique {k : ℕ} (hk : 0<k) (ω : InfiniteSpinState (Plane × Fin k))
    {μ ν : ProbabilityMeasure ConditionalTriple} (hμ : RepresentsPlane ω μ) (hν : RepresentsPlane ω ν) :
    μ=ν := by
  apply ProbabilityMeasure.toMeasure_injective
  apply triple_measure_unique
  intro n c s t
  let f : Fin n ↪ (Plane × Fin k) :=
    (show Fin n ↪ Fin n × Fin 3 from ⟨fun i => (i,c i),fun _ _ h => congrArg Prod.fst h⟩).trans
      (referenceCells k hk n)
  have hc (i : Fin n) : planeColour (f i).1=c i := reference_colour hk (i,c i)
  simpa only [hc] using (hμ n f s t).symm.trans (hν n f s t)

/-- Each infinite frustration-free triangular state has a unique probability
measure on ordered physical phase densities. Every finite cylinder is recovered
from this one measure. -/
theorem triangular_infinite_mixture {k : ℕ} (hk : 0<k) (z : ℝ) (hz : 0<z) (hz' : z<1)
    (ω : InfiniteSpinState (Plane × Fin k)) (hω : InfiniteFrustrationFree ω z) :
    ∃! μ : ProbabilityMeasure ConditionalTriple,
      (∀ᵐ D ∂(μ : Measure ConditionalTriple), IsPhaseDensity z D.val) ∧ RepresentsPlane ω μ := by
  obtain ⟨ν,H,rep⟩ := plane_zero_energy_mixture hk z hz hz' ω hω
  let f := reconstructTriple
  have hf : AEMeasurable f (ν : Measure FrequencySpace) := reconstructTriple_continuous.measurable.aemeasurable
  let μ := ν.map hf
  have phase : ∀ᵐ D ∂(μ : Measure ConditionalTriple), IsPhaseDensity z D.val := by
    have h : ∀ᵐ D ∂(μ : Measure ConditionalTriple), (∀ i,D.val i*D.val i=D.val i) ∧
        localExpectation (siteTensor D.val) (faceWordExcess z)=0 :=
      (ae_map_iff hf (zero_energy_closed z).measurableSet).mpr H
    filter_upwards [h] with D hD
    rcases D with ⟨_,p,rfl⟩
    apply pure_face z _ _ (fun i => reconstructed_trace _) hD.2
    intro i
    have herm := reconstructed_hermitian (colourMarginal p i)
    have he : (conditionalSpin p i)ᴴ * conditionalSpin p i=conditionalSpin p i :=
      (congrArg (· * conditionalSpin p i) herm.eq).trans (hD.1 i)
    refine ⟨hD.1 i,?_⟩
    change (conditionalSpin p i).PosSemidef
    exact he ▸ posSemidef_conjTranspose_mul_self (conditionalSpin p i)
  have hm : RepresentsPlane ω μ := by
    intro n g s t
    rw [rep,ProbabilityMeasure.toMeasure_map,integral_map hf]
    · rfl
    · exact (continuous_finsetProd _ fun i _ => triple_entry _ (s i) (t i)).aestronglyMeasurable
  exact ⟨μ,⟨phase,hm⟩,fun ν' hν' => plane_measure_unique hk ω hν'.2 hm⟩

end Baxter.XYZ
