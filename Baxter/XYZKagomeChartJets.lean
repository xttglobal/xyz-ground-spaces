/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeAffineRows
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.Localization.Submodule

/-! Infinitesimal detection for the scheme defined by the affine
face rows. The finite-order tests below retain possible nilpotents. -/
noncomputable section
namespace Baxter.XYZ

variable {R : Type*} [CommRing R]

/-- The order-`n` pointed quotient of the local ring. -/
abbrev PointJet (P : Ideal R) [P.IsPrime] (n : ℕ) :=
  (Localization.AtPrime P) ⧸ ((IsLocalRing.maximalIdeal (Localization.AtPrime P))^n)

def toPointJet (P : Ideal R) [P.IsPrime] (n : ℕ) : R →+* PointJet P n :=
  (Ideal.Quotient.mk _).comp (algebraMap R (Localization.AtPrime P))

theorem pointJets_detect [IsNoetherianRing R] (r : R) :
    r=0 ↔ ∀ (P : Ideal R) (_ : P.IsMaximal) (n : ℕ), toPointJet P n r=0 := by
  constructor
  · rintro rfl P h n
    exact map_zero _
  · intro h
    apply eq_zero_of_localization
    intro P hP
    let m := IsLocalRing.maximalIdeal (Localization.AtPrime P)
    have ht : algebraMap R (Localization.AtPrime P) r ∈ ⨅ n : ℕ, m^n :=
      Ideal.mem_iInf.mpr (fun n => Ideal.Quotient.eq_zero_iff_mem.mp (h P hP n))
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing m Ideal.IsPrime.ne_top'] at ht
    exact ht

section ComplexJets

variable [Algebra ℂ R] [IsLocalRing R] (φ : R →ₐ[ℂ] ℂ)
    (hφ : RingHom.ker φ.toRingHom = IsLocalRing.maximalIdeal R)

def jetResidue (n : ℕ) : (R ⧸ (IsLocalRing.maximalIdeal R)^(n+1)) →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ _ φ (fun r hr => by
    change r ∈ RingHom.ker φ.toRingHom
    rw [hφ]
    exact Ideal.pow_le_self (by omega) hr)

theorem jetResidue_units (n : ℕ) (a) (h : jetResidue φ hφ n a ≠ 0) : IsUnit a := by
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
  have hr : r ∉ IsLocalRing.maximalIdeal R := by
    rw [←hφ]
    exact h
  exact (IsLocalRing.notMem_maximalIdeal.mp hr).map (Ideal.Quotient.mk _)

theorem jetResidue_nil (n : ℕ) (a) (h : jetResidue φ hφ n a = 0) : IsNilpotent a := by
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
  have hr : r∈IsLocalRing.maximalIdeal R := hφ ▸ (show r ∈ RingHom.ker φ.toRingHom from h)
  refine ⟨n+1,?_⟩
  rw [←map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hr _)

end ComplexJets

variable {x y : ℕ} [NeZero x] [NeZero y]

/-- Membership in a physical chart ideal is equivalent to vanishing in
all finite-order local rings of that very quotient. -/
theorem chartFaceIdeal_mem_iff_jets (z : ℂ) (s : Word (Edge x y)) (f : ChartRing x y) :
    f∈chartFaceIdeal z s ↔
      ∀ (P : Ideal ((ChartRing x y) ⧸ chartFaceIdeal z s)) (_ : P.IsMaximal) (n : ℕ),
        toPointJet P n (Ideal.Quotient.mk _ f)=0 := by
  rw [←Ideal.Quotient.eq_zero_iff_mem,pointJets_detect]

/-- Detect affine functions with ordinary powers of maximal ideals before
localization. The local and unlocalized finite quotients are canonically
isomorphic at a maximal ideal. -/
theorem maximalPowers_detect {B : Type*} [CommRing B] [IsNoetherianRing B] (b : B)
    (h : ∀ (P : Ideal B) (_ : P.IsMaximal) (n : ℕ), Ideal.Quotient.mk (P^(n+1)) b=0) : b=0 := by
  apply (pointJets_detect b).mpr
  intro P hP n
  cases n with
  | zero =>
    change Ideal.Quotient.mk (_^0) _=0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    simp
  | succ n =>
    let η := IsLocalization.AtPrime.equivQuotMaximalIdealPow P (Localization.AtPrime P) (n+1)
    have H := congrArg η (h P hP n)
    change Ideal.Quotient.mk _ (algebraMap B (Localization.AtPrime P) b)=0
    simpa only [η,IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk,map_zero] using H

/-- Every closed point of a complex affine polynomial quotient has
complex residue, retaining the specified scalar map. -/
theorem complex_point_of_maximal {J : Type*} [Finite J] (I : Ideal (MvPolynomial J ℂ))
    (P : Ideal ((MvPolynomial J ℂ) ⧸ I)) [P.IsMaximal] :
    ∃ φ : ((MvPolynomial J ℂ) ⧸ I) →ₐ[ℂ] ℂ, RingHom.ker φ.toRingHom=P := by
  let q := Ideal.Quotient.mk I
  have hP : (P.comap q).IsMaximal := Ideal.comap_isMaximal_of_surjective q (Ideal.Quotient.mk_surjective)
  obtain ⟨t,ht⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hP
  have hI (r : MvPolynomial J ℂ) (hr : r∈I) : MvPolynomial.aeval t r=0 := by
    apply (MvPolynomial.mem_vanishingIdeal_singleton_iff t r).mp
    rw [←ht]
    change q r ∈ P
    rw [show q r=0 from Ideal.Quotient.eq_zero_iff_mem.mpr hr]
    exact P.zero_mem
  let φ := Ideal.Quotient.liftₐ I (MvPolynomial.aeval t) hI
  refine ⟨φ,?_⟩
  ext a
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
  change MvPolynomial.aeval t r=0 ↔ r∈P.comap q
  rw [ht,MvPolynomial.mem_vanishingIdeal_singleton_iff]

end Baxter.XYZ
