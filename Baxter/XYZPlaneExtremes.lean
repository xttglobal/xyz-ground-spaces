/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZPlaneClassification
import Baxter.XYZPhaseAverages
import Baxter.XYZPhaseCoordinates
import Baxter.XYZExtremeMeasures
import Mathlib.MeasureTheory.Measure.DiracProba

noncomputable section
open Matrix MeasureTheory
open scoped ENNReal
namespace Baxter.XYZ

theorem InfiniteSpinState.eq_of_fin {A : Type} {ω η : InfiniteSpinState A}
    (h : ∀ n (f : Fin n ↪ A),ω.density f=η.density f) : ω=η := by
  have allD {I : Type} [Fintype I] [DecidableEq I] (f : I ↪ A) : ω.density f=η.density f := by
    let e := Fintype.equivFin I
    let g := e.symm.toEmbedding.trans f
    have eq : e.toEmbedding.trans g=f := by ext i; simp [g]
    rw [← eq,ω.consistent,η.consistent,h _ g]
  cases ω
  cases η
  congr 1
  funext I F T f
  exact allD f

theorem state_eq_of_phase_law {k : ℕ} {ω η : InfiniteSpinState (Plane × Fin k)}
    {μ : ProbabilityMeasure ConditionalTriple} (hω : RepresentsPlane ω μ) (hη : RepresentsPlane η μ) :
    ω=η := by
  apply InfiniteSpinState.eq_of_fin
  intro n f
  ext s t
  exact (hω n f s t).trans (hη n f s t).symm

def planeBlend (k : ℕ) (ω η ξ : InfiniteSpinState (Plane × Fin k)) (a b : ℝ≥0∞) :=
  ∀ n (f : Fin n ↪ (Plane × Fin k)) (s t : Word (Fin n)),
    ω.density f s t=(a.toReal:ℂ)*η.density f s t+(b.toReal:ℂ)*ξ.density f s t

/-- An extreme frustration-free state admits only trivial convex decompositions
into normalized frustration-free states. -/
def ExtremePlane {k : ℕ} (z : ℝ) (ω : InfiniteSpinState (Plane × Fin k)) :=
  InfiniteFrustrationFree ω z ∧ ∀ (η ξ : InfiniteSpinState (Plane × Fin k)) (a b : ℝ≥0∞),
    a≠0 → b≠0 → a+b=1 → InfiniteFrustrationFree η z → InfiniteFrustrationFree ξ z →
    planeBlend k ω η ξ a b → η=ω

private theorem mixed_rep {k : ℕ} (z : ℝ) (μ : ProbabilityMeasure ConditionalTriple)
    (hμ : ∀ᵐ D ∂(μ : Measure ConditionalTriple), IsPhaseDensity z D.val) :
    RepresentsPlane (mixedSpinState z μ hμ (fun j : Plane × Fin k => planeColour j.1)) μ := fun _ _ _ _ => rfl

private def lawBlend {A : Type*} [MeasurableSpace A] (ν τ : ProbabilityMeasure A)
    (a b : ℝ≥0∞) (h : a+b=1) : ProbabilityMeasure A :=
  ⟨a • (ν : Measure A)+b • (τ : Measure A),⟨by simp [h]⟩⟩

private theorem moment_blend {k : ℕ} (ν τ : ProbabilityMeasure ConditionalTriple)
    (a b : ℝ≥0∞) (hab : a+b=1) {n : ℕ} (f : Fin n ↪ (Plane × Fin k)) (s t : Word (Fin n)) :
    (∫ D, phaseTensor (fun i => planeColour (f i).1) D s t ∂(lawBlend ν τ a b hab : Measure _)) =
    (a.toReal:ℂ)*(∫ D,phaseTensor (fun i => planeColour (f i).1) D s t ∂(ν : Measure _))+
    (b.toReal:ℂ)*(∫ D,phaseTensor (fun i => planeColour (f i).1) D s t ∂(τ : Measure _)) := by
  have ha : a≠⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
  have hb : b≠⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
  let g := fun D => phaseTensor (fun i => planeColour (f i).1) D s t
  have hi (μ : ProbabilityMeasure ConditionalTriple) : Integrable g (μ : Measure ConditionalTriple) :=
    (phaseTensor_entry _ s t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ D,g D ∂(a • (ν : Measure ConditionalTriple)+b • (τ : Measure ConditionalTriple)))=_
  rw [integral_add_measure ((hi ν).smul_measure ha) ((hi τ).smul_measure hb),integral_smul_measure,integral_smul_measure]
  rfl

private theorem extreme_iff_law {k : ℕ} (hk : 0<k) (z : ℝ) (hz : 0<z) (hz' : z<1)
    (ω : InfiniteSpinState (Plane × Fin k)) (hω : InfiniteFrustrationFree ω z)
    (μ : ProbabilityMeasure ConditionalTriple) (hs : ∀ᵐ D ∂(μ : Measure ConditionalTriple), IsPhaseDensity z D.val)
    (rep : RepresentsPlane ω μ) : ExtremePlane z ω ↔ ExtremeProbability μ := by
  constructor
  · intro H ν τ a b ha hb hab h
    have supp := split_support ha hb h hs
    let η := mixedSpinState z ν supp.1 (fun j : Plane × Fin k => planeColour j.1)
    let ξ := mixedSpinState z τ supp.2 (fun j : Plane × Fin k => planeColour j.1)
    have eq : μ=lawBlend ν τ a b hab := ProbabilityMeasure.toMeasure_injective h
    have same : η=ω := H.2 η ξ a b ha hb hab (mixedPlane_frustrationFree k z ν supp.1)
      (mixedPlane_frustrationFree k z τ supp.2) (by
        intro n f s t
        rw [rep n f s t,eq]
        exact moment_blend ν τ a b hab f s t)
    exact plane_measure_unique hk ω (same ▸ mixed_rep z ν supp.1) rep
  · intro H
    refine ⟨hω,?_⟩
    intro η ξ a b ha hb hab hη hξ h
    obtain ⟨ν,⟨_,rη⟩,_⟩ := triangular_infinite_mixture hk z hz hz' η hη
    obtain ⟨τ,⟨_,rξ⟩,_⟩ := triangular_infinite_mixture hk z hz hz' ξ hξ
    have rb : RepresentsPlane ω (lawBlend ν τ a b hab) := by
      intro n f s t
      rw [h n f s t,rη n f s t,rξ n f s t]
      exact (moment_blend ν τ a b hab f s t).symm
    have eq := plane_measure_unique hk ω rep rb
    have same := H ν τ a b ha hb hab (congrArg ProbabilityMeasure.toMeasure eq)
    subst ν
    exact state_eq_of_phase_law rη rep

/-- The extremal infinite-volume frustration-free states are exactly the pure
three-colour coherent products. -/
theorem triangular_extremal {k : ℕ} (hk : 0<k) (z : ℝ) (hz : 0<z) (hz' : z<1)
    (ω : InfiniteSpinState (Plane × Fin k)) :
    ExtremePlane z ω ↔ ∃ (D : Fin 3 → QubitOp) (hD : IsPhaseDensity z D), ω=coherentPlaneState k z D hD := by
  have dirac_rep (D : ConditionalTriple) (hd : IsPhaseDensity z D.val) :
      RepresentsPlane (coherentPlaneState k z D.val hd) (diracProba D) := by
    intro n f s t
    simp [diracProba]
    rfl
  constructor
  · intro h
    obtain ⟨μ,⟨hs,rep⟩,_⟩ := triangular_infinite_mixture hk z hz hz' ω h.1
    obtain ⟨D,e⟩ := (extreme_probability_iff_dirac μ).mp
      ((extreme_iff_law hk z hz hz' ω h.1 μ hs rep).mp h)
    rw [e,ae_dirac_eq] at hs
    refine ⟨D.val,hs,?_⟩
    have eq : μ=diracProba D := ProbabilityMeasure.toMeasure_injective e
    exact state_eq_of_phase_law (eq ▸ rep) (dirac_rep D hs)
  · rintro ⟨D,hd,rfl⟩
    let d : ConditionalTriple := ⟨D,phase_in_conditional_range hd⟩
    let μ := diracProba d
    have ff := coherentPlane_frustrationFree k z D hd
    have supp : ∀ᵐ D' ∂(μ : Measure ConditionalTriple), IsPhaseDensity z D'.val := by
      change ∀ᵐ D' ∂Measure.dirac d, _
      rw [ae_dirac_eq]; exact hd
    exact (extreme_iff_law hk z hz hz' _ ff μ supp (dirac_rep d hd)).mpr
      ((extreme_probability_iff_dirac μ).mpr ⟨d,rfl⟩)

end Baxter.XYZ
