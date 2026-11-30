/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeNormalizationSpinRing
import Baxter.XYZKagomeNormalizationIntegral
import Mathlib.RingTheory.PowerSeries.Trunc

noncomputable section
open scoped Classical
namespace Baxter.XYZ.Collision
open Honeycomb

variable {x y : ℕ} [NeZero x] [NeZero y] [Fact (1 < x)] [Fact (1 < y)]
variable {z : ℂ} {a : Fin 4 → ℂ} (A : ∀ i, Arc z (a i))

abbrev spinPolynomials (M : Matching x y) (k : Fin 4) :=
  Algebra.adjoin ℂ (Set.range (spinGerm A M k))

/-- The two repeated-colour edges at the pinned vertex recover the common
uniformizer by taking half their difference. -/
theorem spin_parameter (M : Matching x y) (k : Fin 4) :
    (fun _ : Mask (cycleCount M-1) => (PowerSeries.X : Disc)) ∈ spinPolynomials A M k := by
  let r := (originPerm M).symm 0
  let e (d : Fin 3) : Edge x y := honeycombFace (0,false) d
  have eval (d : Fin 3) (b : Mask (cycleCount M-1)) :
      spinGerm A M k (e d) b = markedCoords A (r,k) d := by
    change markedCoords A ((branchEquiv M b).val.2,k)
      ((branchEquiv M b).val.1.val.val (honeycombFace (0,false) d)) = _
    rw [branch_singleton,(branchEquiv M b).val.1.property d]
  have numerals : ∀ v : Fin 3, v+1 ≠ v ∧ v+2 ≠ v ∧ v+2 ≠ v+1 := by decide
  have diff : spinGerm A M k (e (r+1)) - spinGerm A M k (e (r+2)) =
      (2 : ℂ) • (fun _ : Mask (cycleCount M-1) => (PowerSeries.X : Disc)) := by
    funext b
    change spinGerm A M k (e (r+1)) b - spinGerm A M k (e (r+2)) b = (2:ℂ) • _
    rw [eval,eval,two_smul]
    simp [markedCoords,(numerals r).1,(numerals r).2.1,(numerals r).2.2]
  have mem (d : Fin 3) : spinGerm A M k (e d) ∈ spinPolynomials A M k :=
    Algebra.subset_adjoin ⟨_,rfl⟩
  have h := (spinPolynomials A M k).sub_mem (mem (r+1)) (mem (r+2))
  rw [diff] at h
  simpa [smul_smul] using (spinPolynomials A M k).smul_mem h ((2:ℂ)⁻¹)

private theorem polynomial_mem (M : Matching x y) (k : Fin 4) (p : Polynomial ℂ) :
    (fun _ : Mask (cycleCount M-1) => (p : Disc)) ∈ spinPolynomials A M k := by
  let S := spinPolynomials A M k
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have eq : (fun _ : Mask (cycleCount M-1) => ((p+q : Polynomial ℂ) : Disc)) =
        (fun _ => (p : Disc)) + (fun _ => (q : Disc)) := by
      funext b
      exact Polynomial.coe_add p q
    rw [eq]
    exact S.add_mem hp hq
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_pow,Polynomial.coe_X]
    exact S.mul_mem (S.algebraMap_mem c) (S.pow_mem (spin_parameter A M k) n)

/-- A branch tuple belongs to the local ring exactly when each finite Taylor
jet comes from a polynomial in the physical edge slopes. -/
theorem actual_spin_completion (M : Matching x y) (k : Fin 4) (f : Mask (cycleCount M-1) → Disc) :
    f ∈ localRing (cycleCount M-1) ↔
      ∀ N : ℕ, ∃ g ∈ spinPolynomials A M k, ∀ b, (PowerSeries.X : Disc)^N ∣ f b-g b := by
  let S := spinPolynomials A M k
  constructor
  · rw [← actual_spin_ring A M k]
    intro hf N
    induction hf using Algebra.adjoin_induction with
    | mem h hm => exact ⟨h,Algebra.subset_adjoin hm,fun b => by simp⟩
    | algebraMap v =>
      refine ⟨fun _ => (PowerSeries.trunc N v : Disc),polynomial_mem A M k _,fun b => ?_⟩
      apply PowerSeries.X_pow_dvd_iff.mpr
      intro i hi
      change PowerSeries.coeff i (v-(PowerSeries.trunc N v : Disc))=0
      simp [PowerSeries.coeff_trunc,hi]
    | add h j _ _ ih ij =>
      obtain ⟨u,hu,h₁⟩ := ih
      obtain ⟨v,hv,h₂⟩ := ij
      refine ⟨u+v,S.add_mem hu hv,fun b => ?_⟩
      convert dvd_add (h₁ b) (h₂ b) using 1
      simp
      ring
    | mul h j _ _ ih ij =>
      obtain ⟨u,hu,h₁⟩ := ih
      obtain ⟨v,hv,h₂⟩ := ij
      refine ⟨u*v,S.mul_mem hu hv,fun b => ?_⟩
      convert dvd_add (dvd_mul_of_dvd_left (h₁ b) (j b))
        (dvd_mul_of_dvd_right (h₂ b) (u b)) using 1
      simp
      ring
  · intro h
    obtain ⟨g,hg,hd⟩ := h (cycleCount M-1)
    choose v hv using hd
    have eq : f = g + ((PowerSeries.X : Disc)^(cycleCount M-1)) • v := by
      funext b
      change f b = g b + PowerSeries.X^(cycleCount M-1)*v b
      rw [← hv]; ring
    rw [eq]
    apply (localRing _).add_mem _ (conductor_inclusion _ _)
    have inclusion : S ≤ (localRing (cycleCount M-1)).restrictScalars ℂ := by
      apply Algebra.adjoin_le
      rintro _ ⟨e,rfl⟩
      exact spinGerm_mem A M k e
    exact inclusion hg

end Baxter.XYZ.Collision
