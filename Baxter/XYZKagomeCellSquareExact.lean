/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCellSquareRings
import Baxter.XYZKagomeCellUnit
import Baxter.XYZKagomeArraySquare

/-! Exactness of the physical augmented square on each full-cover
intersection, with the chart inclusions as its arrows. -/
noncomputable section
namespace Baxter.XYZ.Cech
open LocalKoszul

variable {n k x y : ℕ} [NeZero x] [NeZero y] (e : Fin n ≃ Edge x y)
variable (index : Fin k ≃ (Cell x y × Bool) × Bool) (c : Fin n → Option Bool)

def principalInclusion (b : Bool) : cellRing c →+* cellRing (principalCell b c) :=
  characterInclusion (refines_inclusion (principal_refines b c))

def overlapInclusion : cellRing c →+* cellRing (overlapCell n) := characterInclusion toOverlap

theorem cell_square_exact (z : ℂ) (hz : z^2≠1)
    (x₀ : ExteriorArray k (cellRing c)) (y₀ : ExteriorArray k (cellRing (principalCell false c)))
    (z₀ : ExteriorArray k (cellRing (principalCell true c))) (w₀ : ExteriorArray k (cellRing (overlapCell n))) :
    let f := cellRows e c index z
    let i := principalInclusion c false
    let j := principalInclusion c true
    let p := overlapInclusion (principalCell false c)
    let q := overlapInclusion (principalCell true c)
    arrayD f x₀=0 → arrayD (i ∘ f) y₀=i ∘ x₀ → arrayD (j ∘ f) z₀=j ∘ x₀ →
      arrayD (p ∘ i ∘ f) w₀=p ∘ y₀-q ∘ z₀ →
    ∃ a b d l, arrayD f a=x₀ ∧ i ∘ a-arrayD (i ∘ f) b=y₀ ∧ j ∘ a-arrayD (j ∘ f) d=z₀ ∧
      q ∘ d-p ∘ b+arrayD (p ∘ i ∘ f) l=w₀ := by
  dsimp only
  intro hx hy hz' hw
  let f := cellRows e c index z
  let A := cellRing c
  let U := cellRing (principalCell false c)
  let V := cellRing (principalCell true c)
  let W := cellRing (overlapCell n)
  letI : Algebra A U := (principalInclusion c false).toAlgebra
  letI : Algebra A V := (principalInclusion c true).toAlgebra
  letI : Algebra A W := (overlapInclusion c).toAlgebra
  let i := Algebra.ofId A U
  let j := Algebra.ofId A V
  let p : U →ₐ[A] W := refineAlgebra (refines_inclusion (principal_refines false c)) toOverlap
  let q : V →ₐ[A] W := refineAlgebra (refines_inclusion (principal_refines true c)) toOverlap
  let d (b : Bool) : A := AddMonoidAlgebra.single (cellDenominator b c) 1
  letI : IsLocalizedModule.Away (d false) i.toLinearMap :=
    (isLocalizedModule_iff_isLocalization' (Submonoid.powers (d false)) U).mpr (affine_cell_localization false c)
  letI : IsLocalizedModule.Away (d true) j.toLinearMap :=
    (isLocalizedModule_iff_isLocalization' (Submonoid.powers (d true)) V).mpr (affine_cell_localization true c)
  letI : IsLocalizedModule.Away (d true) p.toLinearMap := secondary_localization false c
  letI : IsLocalizedModule.Away (d false) q.toLinearMap := secondary_localization true c
  have unit (a b : ℕ) : generated (List.ofFn f) ⊔ Ideal.span {d false^a,d true^b}=⊤ := by
    let powers (t : Bool) := if t then b else a
    have h := cell_rows_denominators_unit e c index z hz powers
    have eq : Set.range (fun b => d b^(powers b))={d false^a,d true^b} := by
      ext x
      simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
      constructor
      · rintro ⟨t,rfl⟩
        cases t <;> simp [powers]
      · rintro (rfl|rfl)
        · exact ⟨false,rfl⟩
        · exact ⟨true,rfl⟩
    exact eq ▸ h
  apply array_square_exact f (d false) (d true) unit i j p q _ x₀ y₀ z₀ w₀ hx hy hz' hw
  ext1 a


end Baxter.XYZ.Cech
