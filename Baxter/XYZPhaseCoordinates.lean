/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZPhaseTopology
import Baxter.XYZPlaneProducts

noncomputable section
open Matrix
open scoped ComplexOrder
namespace Baxter.XYZ

/-- The distribution of the six Pauli effects in a one-spin density matrix. -/
def qubitFrequencies (D : QubitOp) (hp : D.PosSemidef) (ht : D.trace=1) : stdSimplex ℝ Observation :=
  ⟨fun o => (localExpectation D (effect o)).re,
    fun o => (Complex.nonneg_iff.mp (expectation_nonneg hp (effect_positive o))).1,by
      rw [← Complex.re_sum,← map_sum,effects_sum,expectation_apply,Matrix.mul_one,ht,Complex.one_re]⟩

theorem reconstruct_frequencies (D : QubitOp) (hp : D.PosSemidef) (ht : D.trace=1) :
    reconstructDensity (qubitFrequencies D hp ht)=D := by
  have hb (o) : ((qubitFrequencies D hp ht).val o : ℂ)=localExpectation D (effect o) := by
    apply Complex.ext
    · rfl
    · exact (Complex.nonneg_iff.mp (expectation_nonneg hp (effect_positive o))).2
  have hx (A : QubitOp) : (reconstructDensity (qubitFrequencies D hp ht)*A).trace=(D*A).trace := by
    have h := congrArg (localExpectation D) (reconstruct_observable A)
    simp only [map_sum,map_smul,smul_eq_mul,expectation_apply] at h
    simpa only [reconstructDensity,Matrix.sum_mul,Matrix.smul_mul,Matrix.trace_sum,
      Matrix.trace_smul,smul_eq_mul,hb,expectation_apply,mul_comm] using h
  ext i j
  simpa only [Matrix.trace_mul_single,MulOpposite.op_one,one_smul] using hx (Matrix.single j i (1:ℂ))

def jointFrequencies (q : Fin 3 → stdSimplex ℝ Observation) : FrequencySpace :=
  ⟨fun s => ∏ i,(q i).val (s i),fun _ => Finset.prod_nonneg fun i _ => (q i).property.1 _,by
    rw [← Fintype.prod_sum]; simp only [(q _).property.2,Finset.prod_const_one]⟩

theorem jointFrequencies_marginal (q : Fin 3 → stdSimplex ℝ Observation) (j : Fin 3) :
    colourMarginal (jointFrequencies q) j=q j := by
  apply Subtype.ext
  funext o
  let a (i : Fin 3) (b : Observation) := if i=j ∧ b≠o then 0 else (q i).val b
  have term (s : CellOutcome) : (if s j=o then ∏ i,(q i).val (s i) else 0)=∏ i,a i (s i) := by
    by_cases he : s j=o
    · rw [if_pos he]
      apply Finset.prod_congr rfl
      rintro i _
      by_cases hi : i=j
      · subst i; simp [a,he]
      · simp [a,hi]
    · rw [if_neg he,Finset.prod_eq_zero (Finset.mem_univ j) (by simp [a,he])]
  have factor (i : Fin 3) : (∑ b,a i b) = if i=j then (q j).val o else 1 := by
    by_cases H : i=j
    · subst i
      simp [a]
    · simpa [a,H] using (q i).property.2
  change (∑ s : CellOutcome, if s j=o then ∏ i,(q i).val (s i) else 0)=_
  simp_rw [term]
  rw [← Fintype.prod_sum]
  simp [factor]

/-- Every physical ordered phase is a point of the compact phase-measure
ambient space, including phases with repeated spin rays. -/
theorem phase_in_conditional_range {z : ℝ} {D : Fin 3 → QubitOp} (hD : IsPhaseDensity z D) :
    D∈Set.range conditionalSpin := by
  let q i := qubitFrequencies (D i) (phase_positive hD i) (phase_trace hD i)
  refine ⟨jointFrequencies q,?_⟩
  funext i
  rw [conditionalSpin,jointFrequencies_marginal]
  exact reconstruct_frequencies _ _ _

end Baxter.XYZ
