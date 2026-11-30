/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZQuantumMixture
import Baxter.XYZVolume
import Baxter.XYZQubitTomography

noncomputable section
open Matrix MeasureTheory
open scoped ComplexOrder
namespace Baxter.XYZ

abbrev CellOutcome := Fin 3 → Observation

def cellEffect (s : CellOutcome) : Matrix (Word (Fin 3)) (Word (Fin 3)) ℂ :=
  siteTensor (effect ∘ s)

def siteAt (j : Fin 3) (A : QubitOp) : Matrix (Word (Fin 3)) (Word (Fin 3)) ℂ :=
  siteTensor fun i => if i=j then A else 1

def colourMarginal (p : stdSimplex ℝ CellOutcome) (j : Fin 3) : stdSimplex ℝ Observation := by
  refine ⟨fun o => ∑ s, if s j=o then p.val s else 0,fun o => ?_,?_⟩
  · exact Finset.sum_nonneg fun s _ => ite_nonneg (p.property.1 s) le_rfl
  · rw [Finset.sum_comm]
    simpa using p.property.2

def conditionalSpin (p : stdSimplex ℝ CellOutcome) (j : Fin 3) := reconstructDensity (colourMarginal p j)

theorem conditional_trace (p : stdSimplex ℝ CellOutcome) (j : Fin 3) (A : QubitOp) :
    (conditionalSpin p j * A).trace = ∑ s, (p.val s : ℂ)*(dualEffect (s j)*A).trace := by
  classical
  simp only [conditionalSpin,reconstructDensity,Matrix.sum_mul,Matrix.trace_sum,
    Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,colourMarginal,Complex.ofReal_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_eq_single (s j)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem frame_site (j : Fin 3) (A : QubitOp) :
    effectCombination cellEffect (fun s => (dualEffect (s j)*A).trace) = siteAt j A := by
  let c (i : Fin 3) (o : Observation) : ℂ := if i=j then (dualEffect o*A).trace else 1
  have h (i) : effectCombination effect (c i)=(if i=j then A else 1) := by
    by_cases hi : i=j
    · simpa [effectCombination,c,hi] using reconstruct_observable A
    · simpa [effectCombination,c,hi] using effects_sum
  have H := siteTensor_combination effect c
  simp only [h] at H
  rw [siteAt,H,effectCombination]
  apply Finset.sum_congr rfl
  intro s _
  simp [c,cellEffect]

/-- On arbitrary single-spin tests placed in distinct cells, the conditional
expectation factors into the three reconstructed one-site Hermitian matrices. -/
theorem separated_spin_mixture (Q : SymmetricQuantumState (Word (Fin 3))) :
    ∃ μ : ProbabilityMeasure (stdSimplex ℝ CellOutcome),
    ∀ n (c : Fin n → Fin 3) (A : Fin n → QubitOp),
      Q.eval n (siteTensor fun i => siteAt (c i) (A i)) =
      ∫ p : stdSimplex ℝ CellOutcome, ∏ i,(conditionalSpin p (c i) * A i).trace ∂(μ : Measure _) := by
  have hpos (o : CellOutcome) : (cellEffect o).PosSemidef := siteTensor_positive _ fun i => effect_positive _
  have hsum : ∑ o,cellEffect o=1 := measurement_total (I:=Fin 3) effect effects_sum
  obtain ⟨μ,H⟩ := Q.tomographic_mixture cellEffect hpos hsum
  refine ⟨μ,fun n c A => ?_⟩
  have hh := H n (fun i s => (dualEffect (s (c i))*A i).trace)
  simpa only [frame_site,conditional_trace] using hh

end Baxter.XYZ
