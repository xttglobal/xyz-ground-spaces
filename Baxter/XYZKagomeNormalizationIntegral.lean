/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeNormalizationRing
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Localization.Integer

noncomputable section
open scoped Classical
namespace Baxter.XYZ.Collision

/-- Embed regular branch functions into their product of Laurent fraction fields. -/
def meromorphic (n : ℕ) : (Mask n → Disc) →+* (Mask n → FractionRing Disc) :=
  RingHom.pi fun e => (algebraMap Disc (FractionRing Disc)).comp (Pi.evalRingHom _ e)

/-- The regular functions on the normalized discs are precisely the meromorphic
functions integral over the collision ring. -/
theorem integral_branches (n : ℕ) (f : Mask n → FractionRing Disc) :
    ((meromorphic n).comp (localRing n).val.toRingHom).IsIntegralElem f ↔
      ∃ g : Mask n → Disc, meromorphic n g = f := by
  constructor
  · intro h
    have integral (e : Mask n) : IsIntegral Disc (f e) := by
      have h' := h.map (Pi.evalRingHom (fun _ : Mask n => FractionRing Disc) e)
      exact RingHom.IsIntegralElem.of_comp (f :=
        (Pi.evalRingHom _ e).comp (localRing n).val.toRingHom)
        (g := algebraMap Disc (FractionRing Disc)) h'
    choose g hg using fun e => IsIntegrallyClosed.isIntegral_iff.mp (integral e)
    exact ⟨g,funext hg⟩
  · rintro ⟨g,rfl⟩
    have hi : IsIntegral Disc g := Algebra.IsIntegral.isIntegral g
    have h := RingHom.IsIntegralElem.map hi (meromorphic n)
    exact RingHom.IsIntegralElem.of_comp (f := algebraMap Disc (localRing n))
      (g := (meromorphic n).comp (localRing n).val.toRingHom) h

/-- The n-th power of the common parameter clears every branch discrepancy. -/
theorem conductor_inclusion (n : ℕ) (f : Mask n → Disc) :
    ((PowerSeries.X : Disc)^n) • f ∈ localRing n := by
  change ((PowerSeries.X : Disc)^n) • f ∈ (localRing n).toSubmodule.restrictScalars ℂ
  rw [← range_restrict]
  let g := coefficients n f
  refine ⟨fun a => PowerSeries.X^(n-(support a).card)*g a,?_⟩
  have ht (a : Mask n) : (support a).card ≤ n := by simpa using Finset.card_le_univ (support a)
  have hd (a : Mask n) :
      (PowerSeries.X : Disc)^(support a).card * (PowerSeries.X^(n-(support a).card)*g a) =
      PowerSeries.X^n*g a := by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (ht a)]
  funext e
  change ∑ a, character e a • ((PowerSeries.X : Disc)^(support a).card *
    (PowerSeries.X^(n-(support a).card)*g a)) = PowerSeries.X^n * f e
  simp only [hd,PowerSeries.smul_eq_C_mul]
  have hsum : ∑ a, PowerSeries.C (character e a)*g a = f e := by
    have h := congrFun (fourier_coefficients n f) e
    simpa [fourier,PowerSeries.smul_eq_C_mul,g] using h
  change _ = PowerSeries.X^n * f e
  rw [← hsum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Every meromorphic branch tuple is a fraction of the physical collision ring
with a single nonzero denominator from the base disc. -/
theorem common_branch_denominator (n : ℕ) (f : Mask n → FractionRing Disc) :
    ∃ d : Disc, d ≠ 0 ∧ ∃ g : localRing n, meromorphic n g.val = d • f := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors Disc) f
  choose v hv using fun e => hd e
  refine ⟨(PowerSeries.X : Disc)^n * d.val,mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero)
    (nonZeroDivisors.ne_zero d.property),⟨_,conductor_inclusion n v⟩,?_⟩
  funext e
  change algebraMap Disc (FractionRing Disc) (PowerSeries.X^n * v e) =
    ((PowerSeries.X : Disc)^n * d.val) • f e
  simp only [map_mul,hv,Algebra.smul_def,mul_assoc]

end Baxter.XYZ.Collision
