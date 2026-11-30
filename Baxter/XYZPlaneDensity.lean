/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZPlaneCells

noncomputable section
open Matrix MeasureTheory
namespace Baxter.XYZ

private def pickColour {n : ℕ} (c : Fin n → Fin 3) : Fin n ↪ (Fin n × Fin 3) :=
  ⟨fun i => (i,c i),fun _ _ h => congrArg Prod.fst h⟩

private theorem inflate_pick {n : ℕ} (c : Fin n → Fin 3) (A : Fin n → QubitOp) (i : Fin n) (j : Fin 3) :
    inflate (pickColour c) A (i,j)=if j=c i then A i else 1 := by
  classical
  by_cases h : j=c i
  · subst j
    have e : ∃ k,pickColour c k=(i,c i) := ⟨i,rfl⟩
    simp [inflate,e,show e.choose=i from congrArg Prod.fst e.choose_spec]
  · have e : ¬∃ k,pickColour c k=(i,j) := by
      rintro ⟨k,he⟩
      have hk : k=i := congrArg Prod.fst he
      exact h (hk ▸ (congrArg Prod.snd he).symm)
    simp [inflate,h,e]

private theorem plane_cells_selected {k n : ℕ} (hk : 0<k) (z : ℝ) (hz : 0<z) (hz' : z<1)
    (ω : InfiniteSpinState (Plane × Fin k)) (hω : InfiniteFrustrationFree ω z)
    (f : Fin n ↪ (Plane × Fin k)) (A : Fin n → QubitOp) :
    (planeQuantumState hk z hz hz' ω hω).eval n
      (siteTensor fun i => siteAt (planeColour (f i).1) (A i)) =
      localExpectation (ω.density f) (siteTensor A) := by
  classical
  let c : Fin n → Fin 3 := fun i => planeColour (f i).1
  let e := pickColour c
  let g := referenceCells k hk n
  have H := plane_marginal_exchange hk z hz hz' ω hω (e.trans g) f
    (fun i => reference_colour hk (e i))
  rw [ω.consistent] at H
  change localExpectation (ω.density g) _ = _
  rw [← H,partialDensity_dual,lift_siteTensor]
  congr 1
  ext s t
  change (∏ i, ∏ j, (if j=c i then A i else 1) (s (i,j)) (t (i,j))) =
    ∏ v,inflate e A v (s v) (t v)
  simp only [Fintype.prod_prod_type,e,inflate_pick]

private theorem tensor_single {I : Type*} [Fintype I] [DecidableEq I] (s t : Word I) :
    siteTensor (fun i => Matrix.single (t i) (s i) (1:ℂ)) = Matrix.single t s 1 := by
  classical
  ext a b
  simp [siteTensor,Matrix.single_apply,Fintype.prod_boole,funext_iff,forall_and]

/-- A single probability law reproduces every matrix entry of every finite
physical triangular density, by the three Hermitian trace-one marginal matrices. -/
theorem plane_density_mixture {k : ℕ} (hk : 0<k) (z : ℝ) (hz : 0<z) (hz' : z<1)
    (ω : InfiniteSpinState (Plane × Fin k)) (hω : InfiniteFrustrationFree ω z) :
    ∃ μ : ProbabilityMeasure (stdSimplex ℝ CellOutcome), ∀ n
      (f : Fin n ↪ (Plane × Fin k)) (s t : Word (Fin n)),
      ω.density f s t =
        ∫ p : stdSimplex ℝ CellOutcome, ∏ i, conditionalSpin p (planeColour (f i).1) (s i) (t i)
        ∂(μ : Measure _) := by
  obtain ⟨μ,H⟩ := separated_spin_mixture (planeQuantumState hk z hz hz' ω hω)
  refine ⟨μ,fun n f s t => ?_⟩
  have h := H n (fun i => planeColour (f i).1) (fun i => Matrix.single (t i) (s i) (1:ℂ))
  rw [plane_cells_selected,tensor_single,expectation_apply] at h
  simpa only [Matrix.trace_mul_single,MulOpposite.op_one,one_smul] using h

end Baxter.XYZ
