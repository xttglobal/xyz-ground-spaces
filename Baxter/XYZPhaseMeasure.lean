/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZPhasePolish
import Baxter.XYZMixtureUniqueness

noncomputable section
open Matrix MeasureTheory BoundedContinuousFunction
open scoped BoundedContinuousFunction Matrix.Norms.Elementwise
namespace Baxter.XYZ

private def tripleWord {n : ℕ} (c : Fin n → Fin 3) (s t : Word (Fin n)) : ConditionalTriple →ᵇ ℂ :=
  mkOfCompact ⟨fun x => ∏ i,x.val (c i) (s i) (t i),
    continuous_finsetProd _ (fun i _ => continuous_phase_entry (c i) (s i) (t i))⟩

private def tripleMonomials : Submonoid (ConditionalTriple →ᵇ ℂ) where
  carrier := {g | ∃ n c s t, @tripleWord n c s t=g}
  one_mem' := by
    refine ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,?_⟩
    ext; simp [tripleWord]
  mul_mem' := by
    rintro g h ⟨n,c,s,t,rfl⟩ ⟨m,d,a,b,rfl⟩
    refine ⟨n+m,Fin.append c d,Fin.append s a,Fin.append t b,?_⟩
    ext x
    simp [tripleWord,Fin.prod_univ_add]

private theorem tripleWord_star {n} (c : Fin n → Fin 3) (s t : Word (Fin n)) :
    star (tripleWord c s t) = tripleWord c t s := by
  ext ⟨_,p,rfl⟩
  change star (∏ i,conditionalSpin p (c i) (s i) (t i))=_
  rw [star_prod]
  exact Finset.prod_congr rfl (fun i _ => (reconstructed_hermitian (colourMarginal p (c i))).apply _ _)

private def tripleAlgebra : StarSubalgebra ℂ (ConditionalTriple →ᵇ ℂ) :=
  { Algebra.adjoin ℂ (tripleMonomials : Set _) with
    star_mem' := by
      let M := Algebra.adjoin ℂ (tripleMonomials : Set (ConditionalTriple →ᵇ ℂ))
      have stable : M ≤ star M := by
        apply Algebra.adjoin_le
        rintro g ⟨n,c,s,t,rfl⟩
        change star (tripleWord c s t) ∈ M
        rw [tripleWord_star]
        exact Algebra.subset_adjoin (show tripleWord c t s ∈ tripleMonomials from ⟨n,c,t,s,rfl⟩)
      exact fun _ h => stable h }

/-- All matrix-entry moments of a physical phase measure determine it
uniquely, including laws supported on phase collisions. -/
theorem triple_measure_unique (μ ν : Measure ConditionalTriple) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (H : ∀ n (c : Fin n → Fin 3) (s t : Word (Fin n)),
      (∫ D : ConditionalTriple, ∏ i,D.val (c i) (s i) (t i) ∂μ)=∫ D : ConditionalTriple, ∏ i,D.val (c i) (s i) (t i) ∂ν) :
    μ=ν := by
  classical
  apply ext_of_forall_mem_subalgebra_integral_eq_of_polish (A:=tripleAlgebra)
  · intro D E hDE
    have diff : ∃ c i j,D.val c i j≠E.val c i j := by
      by_contra! h
      exact hDE (Subtype.ext (funext fun c => Matrix.ext fun i j => h c i j))
    obtain ⟨c,i,j,hij⟩ := diff
    let g := tripleWord (fun _ : Fin 1 => c) (fun _ => i) (fun _ => j)
    have hg : g∈tripleAlgebra := Algebra.subset_adjoin (show g∈tripleMonomials from ⟨1,_,_,_,rfl⟩)
    refine ⟨_,⟨_,⟨g,hg,rfl⟩,rfl⟩,?_⟩
    simpa [g,tripleWord] using hij
  · intro g hg
    change g∈(Algebra.adjoin ℂ (tripleMonomials:Set _)).toSubmodule at hg
    rw [Algebra.adjoin_eq_span,Submonoid.closure_eq] at hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨n,c,s,t,rfl⟩ := hg
      exact H n c s t
    | zero => simp
    | add a b _ _ ha hb =>
      rw [show ((a+b : ConditionalTriple →ᵇ ℂ) : ConditionalTriple → ℂ) = (fun x => a x+b x) from rfl,
        integral_add (a.integrable μ) (b.integrable μ),integral_add (a.integrable ν) (b.integrable ν),ha,hb]
    | smul r a _ ha => simp only [BoundedContinuousFunction.smul_apply,smul_eq_mul,integral_const_mul,ha]

end Baxter.XYZ
