/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechLaurent
import Mathlib.LinearAlgebra.Isomorphisms

noncomputable section
open scoped Classical
namespace Baxter.XYZ.Cech

variable {J : Type} [Fintype J]

abbrev Top (d : Monomial J) := Laurent J ⧸ LinearMap.range (lastBoundary d)

theorem topCohomology_mk (d : Monomial J) (f : Laurent J) :
    topCohomology d (Submodule.Quotient.mk f) = residue d f := rfl

/-- Multiplication by a monomial sends the chart boundaries for d into
those for e whenever its degree lies between zero and the twist increase. -/
theorem multiplication_respects_boundary (d e a : Monomial J)
    (ha : ∀ i, 0 ≤ a i ∧ d i + a i ≤ e i) :
    LinearMap.range (lastBoundary d) ≤
      (LinearMap.range (lastBoundary e)).comap (translate a).toLinearMap := by
  rw [lastBoundary_range,lastBoundary_range]
  intro f hf
  rw [Finsupp.mem_supported'] at hf
  change translate a f ∈ Supported ((gap e)ᶜ)
  apply (Finsupp.mem_supported' ℂ _).mpr
  intro k hk
  rw [translate_coeff]
  apply hf
  simp only [Set.mem_compl_iff,not_not] at hk ⊢
  intro i
  have H := hk i
  have H' := ha i
  change d i < k i - a i ∧ k i - a i < 0
  omega

def multiplyTop (d e a : Monomial J) (ha : ∀ i, 0 ≤ a i ∧ d i + a i ≤ e i) :
    Top d →ₗ[ℂ] Top e :=
  (LinearMap.range (lastBoundary d)).mapQ _ (translate a).toLinearMap
    (multiplication_respects_boundary d e a ha)

theorem multiplyTop_mk (d e a : Monomial J) (ha) (f : Laurent J) :
    multiplyTop d e a ha (Submodule.Quotient.mk f) = Submodule.Quotient.mk (translate a f) := rfl

/-- In the leftmost Koszul column each undoubled spin contributes twist −2
and each newly doubled spin contributes twist −3. -/
def spinDegree (S : J → Bool) (i : J) : ℤ := if S i then -3 else -2

def exponent (b : J → Bool) (i : J) : ℤ := if b i then -2 else -1

abbrev SpinWords (S : J → Bool) := {b : J → Bool // ∀ i, S i = false → b i = false}

omit [Fintype J] in
private theorem exponent_mem (S : J → Bool) (b : SpinWords S) :
    exponent b.val ∈ gap (spinDegree S) := by
  intro i
  cases hS : S i <;> cases hb : b.val i <;> simp [spinDegree,exponent,hS,hb]
  exact Bool.noConfusion (hb.symm.trans (b.property i hS))

/-- The allowed spin words index the entire top Čech residue box. -/
def wordEquiv (S : J → Bool) : SpinWords S ≃ gap (spinDegree S) where
  toFun b := ⟨exponent b.val,exponent_mem S b⟩
  invFun a := ⟨fun i => decide (a.val i = -2),fun i hi => by
    have h := a.property i
    simp [spinDegree,hi] at h
    simp only [decide_eq_false_iff_not]
    omega⟩
  left_inv b := by
    apply Subtype.ext
    funext i
    cases h : b.val i <;> simp [exponent,h]
  right_inv a := by
    apply Subtype.ext
    funext i
    have h := a.property i
    cases hS : S i <;> simp [spinDegree,hS] at h <;>
      simp only [exponent,decide_eq_true_eq] <;> split <;> omega

/-- A complete spin-word basis in top cohomology, including the case of
two distinct spin pencils on the same black elliptic factor. -/
def spinCoordinates (S : J → Bool) : Top (spinDegree S) ≃ₗ[ℂ] (SpinWords S → ℂ) :=
  (topCohomology _).trans <| (Finsupp.supportedEquivFinsupp _).trans <|
    (Finsupp.domLCongr (wordEquiv S).symm).trans (Finsupp.linearEquivFunOnFinite ℂ ℂ _)

theorem spinCoordinates_mk (S : J → Bool) (f : Laurent J) (b : SpinWords S) :
    spinCoordinates S (Submodule.Quotient.mk f) b = f (exponent b.val) := by
  change (residue (spinDegree S) f).val (exponent b.val) = _
  classical
  simp [residue_apply,exponent_mem S b]

end Baxter.XYZ.Cech
