/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeNormalizationQuadrics
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Trunc

noncomputable section
namespace Baxter.XYZ.Collision

variable {R : Type*} [CommRing R] [Algebra ℂ R]

omit [Algebra ℂ R] in
private theorem constant_substitutable {t : R} (ht : IsNilpotent t) :
    PowerSeries.HasSubst (PowerSeries.C t : PowerSeries R) := by
  change IsNilpotent (PowerSeries.constantCoeff (PowerSeries.C t))
  simpa only [PowerSeries.constantCoeff_C] using ht

/-- Evaluate the common formal parameter at a nilpotent element of a test algebra. -/
def nilpotentDiscMap (t : R) (ht : IsNilpotent t) : Disc →+* R :=
  PowerSeries.constantCoeff.comp
    (PowerSeries.substAlgHom (R:=ℂ) (constant_substitutable ht)).toRingHom

@[simp] theorem nilpotentDiscMap_X (t : R) (ht : IsNilpotent t) :
    nilpotentDiscMap t ht PowerSeries.X = t := by
  change PowerSeries.constantCoeff
    (PowerSeries.substAlgHom (constant_substitutable ht) (PowerSeries.X : Disc)) = t
  rw [PowerSeries.substAlgHom_X,PowerSeries.constantCoeff_C]

@[simp] theorem nilpotentDiscMap_C (t : R) (ht : IsNilpotent t) (c : ℂ) :
    nilpotentDiscMap t ht (PowerSeries.C c) = algebraMap ℂ R c := by
  let s := PowerSeries.substAlgHom (R:=ℂ) (constant_substitutable ht)
  change PowerSeries.constantCoeff (s (algebraMap ℂ Disc c)) = _
  rw [s.commutes]
  exact PowerSeries.constantCoeff_C _

/-- The power-series specialization is forced by its action on constants and
the parameter, since the target value of the parameter is nilpotent. -/
theorem nilpotentDiscMap_unique (t : R) (ht : IsNilpotent t) (ρ : Disc →+* R)
    (hC : ∀ c, ρ (PowerSeries.C c) = algebraMap ℂ R c) (hX : ρ PowerSeries.X = t) :
    ρ = nilpotentDiscMap t ht := by
  let τ := nilpotentDiscMap t ht
  have poly (p : Polynomial ℂ) : ρ (p : Disc) = τ (p : Disc) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [Polynomial.coe_add,map_add,hp,hq]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp [τ,hC,hX]
  have nil := ht
  obtain ⟨N,hN⟩ := nil
  apply RingHom.ext
  intro f
  have eq := PowerSeries.eq_X_pow_mul_shift_add_trunc N f
  have byTrunc (σ : Disc →+* R) (hs : σ PowerSeries.X=t) :
      σ f = σ (PowerSeries.trunc N f : Disc) := by
    have id := congrArg σ eq
    simpa only [map_add,map_mul,map_pow,hs,hN,zero_mul,zero_add] using id
  exact (byTrunc ρ hX).trans ((poly _).trans (byTrunc τ (nilpotentDiscMap_X t ht)).symm)

private def quotientSpecialization {n : ℕ} (t : R) (ht : IsNilpotent t) (y : Fin n → R)
    (h : ∀ i, y i ^ 2 = t^2) : (MvPolynomial (Fin n) Disc ⧸ quadrics n) →+* R :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom (nilpotentDiscMap t ht) y) (by
    intro p hp
    apply RingHom.mem_ker.mp
    apply Ideal.span_le.mpr _ hp
    rintro _ ⟨i,rfl⟩
    apply RingHom.mem_ker.mpr
    simp [h])

/-- An assignment to the remaining cycles with the same square as the anchor
gives a specialization of the collision ring to the test algebra. -/
def cycleSpecialization {n : ℕ} (t : R) (ht : IsNilpotent t) (y : Fin n → R)
    (h : ∀ i, y i ^ 2 = t^2) : localRing n →+* R :=
  (quotientSpecialization t ht y h).comp (collisionPresentation n).symm.toRingEquiv.toRingHom

theorem cycleSpecialization_coordinate {n : ℕ} (t : R) (ht : IsNilpotent t) (y : Fin n → R)
    (h : ∀ i, y i ^ 2 = t^2) (i : Fin n) :
    cycleSpecialization t ht y h ⟨coordinate i,Algebra.subset_adjoin ⟨i,rfl⟩⟩ = y i := by
  let q := Ideal.Quotient.mk (quadrics n) (MvPolynomial.X i)
  have eq : collisionPresentation n q = ⟨coordinate i,Algebra.subset_adjoin ⟨i,rfl⟩⟩ := by
    apply Subtype.ext
    change MvPolynomial.aeval coordinate (MvPolynomial.X i) = _
    simp
  rw [← eq]
  change quotientSpecialization t ht y h ((collisionPresentation n).symm (collisionPresentation n q)) = _
  rw [AlgEquiv.symm_apply_apply]
  exact MvPolynomial.eval₂Hom_X' _ _ _

theorem cycleSpecialization_scalar {n : ℕ} (t : R) (ht : IsNilpotent t) (y : Fin n → R)
    (h : ∀ i, y i ^ 2 = t^2) (f : Disc) :
    cycleSpecialization t ht y h (algebraMap Disc _ f) = nilpotentDiscMap t ht f := by
  change quotientSpecialization t ht y h ((collisionPresentation n).symm (algebraMap Disc _ f)) = _
  rw [(collisionPresentation n).symm.commutes]
  exact MvPolynomial.eval₂Hom_C _ _ _

omit [Algebra ℂ R] in
/-- The base disc and the signed cycle coordinates determine every map out of
the collision ring. -/
theorem cycleHom_ext {n : ℕ} {φ ψ : localRing n →+* R}
    (base : ∀ f : Disc, φ (algebraMap Disc _ f) = ψ (algebraMap Disc _ f))
    (cycles : ∀ i : Fin n, φ ⟨coordinate i,Algebra.subset_adjoin ⟨i,rfl⟩⟩ =
      ψ ⟨coordinate i,Algebra.subset_adjoin ⟨i,rfl⟩⟩) : φ = ψ := by
  apply RingHom.ext
  rintro ⟨f,hf⟩
  change f ∈ Algebra.adjoin Disc (Set.range coordinate) at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact cycles i
  | algebraMap f => exact base f
  | add p q hp hq ep eq =>
    change φ (⟨p,hp⟩ + ⟨q,hq⟩) = ψ (⟨p,hp⟩ + ⟨q,hq⟩)
    rw [map_add,map_add,ep,eq]
  | mul p q hp hq ep eq =>
    change φ (⟨p,hp⟩ * ⟨q,hq⟩) = ψ (⟨p,hp⟩ * ⟨q,hq⟩)
    rw [map_mul,map_mul,ep,eq]

end Baxter.XYZ.Collision
