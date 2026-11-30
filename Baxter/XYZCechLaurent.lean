/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Basic

/-! Laurent-coordinate Čech groups on the two standard affine charts of
each projective line. The product cover uses the tensor product of these
two-chart complexes. Twists are independent in each factor. -/
noncomputable section
open scoped Classical
namespace Baxter.XYZ.Cech

abbrev Monomial (J : Type) := J → ℤ
abbrev Laurent (J : Type) := Monomial J →₀ ℂ
abbrev Supported {J : Type} (s : Set (Monomial J)) := Finsupp.supported ℂ ℂ s

variable {J : Type} [Fintype J]

/-- In the full intersection Laurent trivialization, a polynomial from
the finite chart has nonnegative exponent. In the infinity chart its
exponent is bounded above by the twist of that factor. -/
def chart (d : J → ℤ) (c : J × Bool) : Set (Monomial J) :=
  {v | if c.2 then v c.1 ≤ d c.1 else 0 ≤ v c.1}

def gap (d : J → ℤ) : Set (Monomial J) := {v | ∀ i, d i < v i ∧ v i < 0}

/-- The last Čech differential of the tensor cover. Source charts have
been oriented individually so their restrictions to the top intersection
all have sign +1. -/
def lastBoundary (d : J → ℤ) :
    ((c : J × Bool) → Supported (chart d c)) →ₗ[ℂ] Laurent J :=
  ∑ c : J × Bool, (Supported (chart d c)).subtype.comp (LinearMap.proj c)

theorem lastBoundary_apply (d : J → ℤ) (a) :
    lastBoundary d a = ∑ c : J × Bool, (a c : Laurent J) := by
  simp [lastBoundary,LinearMap.sum_apply]

/-- The open exponent box indexes the Laurent residues that survive
the boundary from every chart. -/
def residue (d : J → ℤ) : Laurent J →ₗ[ℂ] Supported (gap d) := by
  classical
  exact Finsupp.restrictDom ℂ ℂ (gap d)

omit [Fintype J] in
theorem residue_apply (d : J → ℤ) (v : Laurent J) (k : Monomial J) :
    ((residue d v).val k) = if k ∈ gap d then v k else 0 := by
  classical
  simp [residue,Finsupp.filter_apply]

omit [Fintype J] in
theorem residue_onto (d : J → ℤ) : Function.Surjective (residue d) := by
  classical
  exact LinearMap.range_eq_top.mp (Finsupp.range_restrictDom (gap d))

omit [Fintype J] in
private theorem chart_union (d : J → ℤ) : (⋃ c, chart d c) = (gap d)ᶜ := by
  ext k
  simp only [Set.mem_iUnion,Set.mem_compl_iff,gap,Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨i,p⟩,h⟩ hgap
    have := hgap i
    cases p <;> simp [chart] at h <;> omega
  · intro h
    push Not at h
    obtain ⟨i,hi⟩ := h
    by_cases ht : k i ≤ d i
    · exact ⟨(i,true),ht⟩
    · exact ⟨(i,false),by change 0 ≤ k i; omega⟩

theorem lastBoundary_range (d : J → ℤ) :
    LinearMap.range (lastBoundary d) = Supported ((gap d)ᶜ) := by
  classical
  rw [← chart_union]
  change _ = Finsupp.supported ℂ ℂ (⋃ c, chart d c)
  rw [Finsupp.supported_iUnion]
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    rw [lastBoundary_apply]
    exact Submodule.sum_mem _ fun c _ => (le_iSup (fun c => Supported (chart d c)) c) (a c).property
  · apply iSup_le
    intro c v hv
    let a : (j : J × Bool) → Supported (chart d j) := Pi.single c ⟨v,hv⟩
    refine ⟨a,?_⟩
    rw [lastBoundary_apply,Finset.sum_eq_single c]
    · simp [a]
    · intro j _ hj
      simp [a,Pi.single_eq_of_ne hj]
    · simp

theorem residue_exact (d : J → ℤ) : LinearMap.range (lastBoundary d) = LinearMap.ker (residue d) := by
  rw [lastBoundary_range]
  ext v
  simp only [Finsupp.mem_supported',Set.mem_compl_iff,not_not,LinearMap.mem_ker]
  constructor
  · intro h
    apply Subtype.ext
    ext k
    by_cases hk : k ∈ gap d <;> simp [residue_apply,hk,h]
  · intro h k hk
    have hh := congrArg (fun w : Supported (gap d) => w.val k) h
    simpa [residue_apply,hk] using hh

/-- The top Čech cokernel on the multiprojective ambient space,
expressed as finite-support Laurent residues. -/
def topCohomology (d : J → ℤ) :
    (Laurent J ⧸ LinearMap.range (lastBoundary d)) ≃ₗ[ℂ] Supported (gap d) :=
  (Submodule.quotEquivOfEq _ _ (residue_exact d)).trans
    ((residue d).quotKerEquivOfSurjective (residue_onto d))

/-- Multiplication by a Laurent monomial on the full intersection. -/
def translate (a : Monomial J) : Laurent J ≃ₗ[ℂ] Laurent J :=
  Finsupp.domLCongr (Equiv.addRight a)

omit [Fintype J] in
theorem translate_coeff (a : Monomial J) (v : Laurent J) (k : Monomial J) :
    translate a v k = v (k-a) := by
  rfl

end Baxter.XYZ.Cech
