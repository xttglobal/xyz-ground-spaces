/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZClassicalMixture
import Baxter.XYZFace

noncomputable section
open Matrix MeasureTheory
open scoped ComplexOrder
namespace Baxter.XYZ

/-- Matrix of a tensor product of one-site observables in the tensor word basis. -/
def siteTensor {I V : Type*} [Fintype I] (A : I → Matrix V V ℂ) : Matrix (I → V) (I → V) ℂ :=
  of fun s t => ∏ i, A i (s i) (t i)

theorem siteTensor_positive {I V : Type*} [Fintype I] [Fintype V] (A : I → Matrix V V ℂ)
    (hA : ∀ i, (A i).PosSemidef) : (siteTensor A).PosSemidef := by
  classical
  have H (S : Finset I) : (Matrix.of (fun s t : I → V => ∏ i ∈ S, A i (s i) (t i))).PosSemidef := by
    induction S using Finset.induction_on with
    | empty =>
      convert Matrix.posSemidef_vecMulVec_self_star (fun _ : I → V => (1:ℂ)) using 1
      ext
      simp [Matrix.vecMulVec]
    | insert i S hi ih =>
      have h := ((hA i).submatrix fun s : I → V => s i).hadamard ih
      have he : (Matrix.of (fun s t : I → V => ∏ j ∈ insert i S, A j (s j) (t j))) =
          Matrix.hadamard ((A i).submatrix (fun s : I → V => s i) (fun s : I → V => s i))
            (Matrix.of (fun s t : I → V => ∏ j ∈ S, A j (s j) (t j))) := by
        ext s t
        simp [Matrix.hadamard,hi]
      rw [he]
      exact h
  exact H Finset.univ

theorem siteTensor_one {I V : Type*} [Fintype I] [DecidableEq V] :
    siteTensor (fun _ : I => (1 : Matrix V V ℂ)) = 1 := by
  classical
  ext s t
  simp [siteTensor,Matrix.one_apply,Fintype.prod_boole,funext_iff]

/-- Insert the operators on selected sites, with identities on spectator sites. -/
def inflate {I J V : Type*} [DecidableEq V] (e : I ↪ J) (A : I → Matrix V V ℂ) (j : J) :
    Matrix V V ℂ := by
  classical
  exact if h : ∃ i, e i=j then A h.choose else 1

theorem measurement_marginal {I J V O : Type*} [Fintype J] [DecidableEq J]
    [Fintype I] [DecidableEq O] [Fintype O] [DecidableEq V] (e : I ↪ J)
    (E : O → Matrix V V ℂ) (H : ∑ o,E o=1) (s : I → O) :
    (∑ t : J → O, if t ∘ e=s then siteTensor (E ∘ t) else 0) =
      siteTensor (inflate e (E ∘ s)) := by
  classical
  ext x y
  let allowed (j : J) (o : O) := ∀ i, e i=j → o=s i
  have loc (j : J) : (∑ o, if allowed j o then E o (x j) (y j) else 0) =
      inflate e (E ∘ s) j (x j) (y j) := by
    by_cases he : ∃ i, e i=j
    · have heq (o : O) : allowed j o ↔ o=s he.choose := by
        constructor
        · intro h; exact h _ he.choose_spec
        · rintro rfl i hi
          exact congrArg s (e.injective (he.choose_spec.trans hi.symm))
      simp [inflate,he,heq]
    · have hall (o : O) : allowed j o := fun i hi => (he ⟨i,hi⟩).elim
      simp only [hall,if_true,inflate,he,dif_neg,not_false_eq_true]
      simpa only [Matrix.sum_apply] using congrArg (fun M : Matrix V V ℂ => M (x j) (y j)) H
  have allok (t : J → O) : (∀ j, allowed j (t j)) ↔ t ∘ e=s := by
    constructor
    · intro h; exact funext fun i => h _ i rfl
    · intro h j i hij; subst j; exact congrFun h i
  change _ = ∏ j, inflate e (E ∘ s) j (x j) (y j)
  simp_rw [← loc]
  rw [Fintype.prod_sum (fun (j:J) (o:O) => if allowed j o then E o (x j) (y j) else 0)]
  rw [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro t _
  have hp := Fintype.prod_ite_zero (p:=fun j => allowed j (t j)) (f:=fun j => E (t j) (x j) (y j))
  simp only [hp,allok]
  by_cases ht : t ∘ e=s <;> simp [ht,siteTensor]

theorem measurement_total {I V O : Type*} [Fintype I] [DecidableEq I] [Fintype O]
    [DecidableEq V] (E : O → Matrix V V ℂ) (H : ∑ o,E o=1) :
    (∑ s : I → O, siteTensor (E ∘ s)) = 1 := by
  classical
  rw [← siteTensor_one (I:=I)]
  ext x y
  simp only [Matrix.sum_apply, siteTensor,Matrix.of_apply,Function.comp_apply]
  rw [← Fintype.prod_sum (fun (i:I) (o:O) => E o (x i) (y i))]
  apply Finset.prod_congr rfl
  intro i _
  simpa only [Matrix.sum_apply] using congrArg (fun M : Matrix V V ℂ => M (x i) (y i)) H

/-- An infinite, exchangeable quantum state on cells. Its restrictions are
positive normalized linear expectations on the ordinary finite matrix algebras.
Ordered embeddings encode consistency and exchangeability on all cylinders. -/
structure SymmetricQuantumState (V : Type*) [Fintype V] [DecidableEq V] where
  eval : ∀ n : ℕ, Matrix (Fin n → V) (Fin n → V) ℂ →ₗ[ℂ] ℂ
  positive : ∀ n A, A.PosSemidef → 0 ≤ eval n A
  normalized : ∀ n, eval n 1=1
  marginal : ∀ {k n : ℕ} (e : Fin k ↪ Fin n) (A : Fin k → Matrix V V ℂ),
    eval n (siteTensor (inflate e A)) = eval k (siteTensor A)

variable {V O : Type*} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O]

/-- Repeated application of any finite POVM gives a consistent exchangeable
classical word law, including the full Born rule at every joint length. -/
def SymmetricQuantumState.measurements (Q : SymmetricQuantumState V)
    (E : O → Matrix V V ℂ) (hE : ∀ o, (E o).PosSemidef) (hI : ∑ o,E o=1) :
    ExchangeableLaw O where
  weight n s := (Q.eval n (siteTensor (E ∘ s))).re
  nonneg n s := (Complex.nonneg_iff.mp (Q.positive n _ (siteTensor_positive _ (fun i => hE (s i))))).1
  total n := by
    have H := congrArg (Q.eval n) (measurement_total (I:=Fin n) E hI)
    rw [map_sum,Q.normalized] at H
    simpa using congrArg Complex.re H
  marginal {k n} e s := by
    have H := congrArg (Q.eval n) (measurement_marginal e E hI s)
    rw [map_sum,Q.marginal] at H
    have hr := congrArg Complex.re H
    simp only [Complex.re_sum] at hr
    convert hr using 2
    rename_i t _
    by_cases he : t ∘ e=s <;> simp [he]

/-- A probability measure represents the outcomes of every repeated finite
POVM on an exchangeable quantum state. -/
theorem SymmetricQuantumState.measurement_mixture [Nonempty O] (Q : SymmetricQuantumState V)
    (E : O → Matrix V V ℂ) (hE : ∀ o, (E o).PosSemidef) (hI : ∑ o,E o=1) :
    ∃ μ : ProbabilityMeasure (stdSimplex ℝ O), ∀ (k : ℕ) (s : Fin k → O),
      (∫ p : stdSimplex ℝ O, ExchangeableLaw.wordMoment p.val s ∂(μ : Measure _)) =
        (Q.eval k (siteTensor (E ∘ s))).re :=
  (Q.measurements E hE hI).classical_mixture

end Baxter.XYZ
