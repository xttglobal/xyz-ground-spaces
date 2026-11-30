/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeMatchingRegularity
import Baxter.XYZKagomeNegativeJacobian
import Baxter.XYZKagomeLocalExteriorDetection

/-! Reduction modulo the physical face ideal detects every signed
affine Koszul homology class. This uses the collision charts. -/
noncomputable section
namespace Baxter.XYZ
open Collision Honeycomb LocalKoszul MvPolynomial

variable {x y k : ℕ} (index : Fin k ≃ (Cell x y × Bool) × Bool)

theorem generated_physical_rows (z : ℂ) (s : Word (Edge x y)) :
    generated (List.ofFn (polynomialRows index z s))=chartFaceIdeal z s := by
  rw [pivot_generated_span,chartFaceIdeal]
  apply congrArg Ideal.span
  ext p
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact ⟨index i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact List.mem_ofFn.mpr ⟨index.symm i,by simp [polynomialRows]⟩

variable [NeZero x] [NeZero y] [Fact (1<x)] [Fact (1<y)]

/-- On either simultaneous spin chart, a closed exterior array
all of whose coefficients belong to the physical ideal is a boundary. -/
theorem physical_chart_boundary (z : ℝ) (hz : 0<z) (h1 : z<1) (s : Bool)
    (v : ExteriorArray k (ChartRing x y)) (closed : arrayD (polynomialRows index z (fun _ => s)) v=0)
    (coeff : ∀ T,v T∈chartFaceIdeal (z:ℂ) (fun _ => s)) :
    ∃ b,arrayD (polynomialRows index z (fun _ => s)) b=v := by
  let R := ChartRing x y
  let f := polynomialRows index z (fun _ => s)
  let I := chartFaceIdeal (z:ℂ) (fun _ : Edge x y => s)
  apply descend_at_maximals f v closed
  intro P hP hIP
  let B := Localization.AtPrime P
  let φ : R →ₐ[ℂ] B := IsScalarTower.toAlgHom ℂ R B
  obtain ⟨t,ht⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hP
  have pm (r : R) : r∈P ↔ aeval t r=0 := by rw [ht]; exact mem_vanishingIdeal_singleton_iff _ _
  have point : VertexCondition (z:ℂ) t := by
    apply (uniform_chart_ideal (z:ℂ) s t).mp
    intro r hr
    exact (pm _).mp (hIP ((generated_physical_rows index _ _).symm ▸ hr))
  obtain ⟨M,e,he,op,den⟩ := matching_charts_cover z hz h1 t point
  have unit (a : R) (ha : aeval t a≠0) : IsUnit (φ a) :=
    IsLocalization.map_units B (⟨a,fun h => ha ((pm _).mp h)⟩ : P.primeCompl)
  have hd : matchingDenom (z:ℂ) e∈P.primeCompl := fun h => den ((pm _).mp h)
  let Q := (orderedPivots M e).map (pivotEquation z M e)
  have reg : Regular (Q.map φ.toRingHom) := by
    change Regular (Q.map (algebraMap (ChartRing x y) B))
    simpa only [Q,List.map_map] using matching_pivots_regular (S:=B) (z:ℂ) M e he P.primeCompl hd
  have same : generated (List.ofFn (φ.toRingHom ∘ f))=I.map φ.toRingHom := by
    change generated (List.ofFn (φ.toRingHom ∘ f))=(chartFaceIdeal (z:ℂ) (fun _ => s)).map φ.toRingHom
    rw [←generated_physical_rows index (z:ℂ) (fun _ => s),pivot_generated_map,List.map_ofFn]
  have gens : I.map φ.toRingHom=generated (Q.map φ.toRingHom) := by
    rw [←pivot_generated_map,generated_pivots]
    exact matching_chart_ideal z hz h1 s M e φ (unit _ op) (unit _ den)
    exact he
  apply reduction_array_detects (φ.toRingHom ∘ f) _ reg (same.trans gens)
  · change arrayD (φ.toRingHom ∘ f) (fun T => φ.toRingHom (v T))=0
    rw [←arrayD_map,closed]
    exact funext (fun _ => map_zero _)
  · intro T
    rw [same]
    exact Ideal.mem_map_of_mem φ.toRingHom (coeff T)

end Baxter.XYZ
