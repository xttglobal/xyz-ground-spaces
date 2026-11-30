/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomePhysicalGerms
import Baxter.XYZKagomeRegularArc

/-! Physical chart equations detect the restriction kernel on the
regular colouring stratum, including every infinitesimal test. -/
noncomputable section
open MvPolynomial
namespace Baxter.XYZ.Collision

variable {x y : ℕ} [NeZero x] [NeZero y]
variable {R : Type*} [CommRing R] [Algebra ℂ R]

omit [NeZero x] [NeZero y] in
theorem chart_radical_vanish_of_reduced_lift {S : Type*} [CommRing S] [Algebra ℂ S] [IsReduced S]
    (z : ℂ) (s : Bool) (t : Edge x y → R) (u : Edge x y → S)
    (hu : VertexCondition (algebraMap ℂ S z) u) (φ : S →ₐ[ℂ] R) (hφ : ∀ e,φ (u e)=t e)
    (p : ChartRing x y) (hp : p∈(chartFaceIdeal z (fun _ => s)).radical) :
    aeval t p = 0 := by
  obtain ⟨n,hn⟩ := hp
  have he := ((uniform_chart_ideal z s u).mpr hu) hn
  change aeval u (p^n)=0 at he
  rw [map_pow] at he
  have h₀ : aeval u p=0 := isNilpotent_iff_eq_zero.mp ⟨n,he⟩
  have hc : φ.comp (aeval u) = aeval t := by
    apply MvPolynomial.algHom_ext
    intro e
    simp [hφ]
  calc
    aeval t p = φ (aeval u p) := DFunLike.congr_fun hc.symm p
    _ = 0 := by rw [h₀,map_zero]

theorem regular_chart_radical_vanish (φ : R →ₐ[ℂ] ℂ) (units : ∀ r : R,φ r≠0 → IsUnit r)
    (nil : ∀ r : R,φ r=0 → IsNilpotent r) {z : ℂ} (hz : z^2≠1)
    (c : Colouring x y) (f : AffineFace z) (distinct : Function.Injective f.atColour)
    (t : Edge x y → R) (h : VertexCondition (algebraMap ℂ R z) t)
    (residue : ∀ e,φ (t e)=f.atColour (c.val e)) (s : Bool)
    (p : ChartRing x y) (hp : p∈(chartFaceIdeal z (fun _ => s)).radical) : aeval t p = 0 := by
  let F := orderedFace c t h
  have hr := orderedFace_residue φ.toRingHom c t h f.atColour residue
  have constant := (regular_lattice_germs φ.toRingHom units (z:=algebraMap ℂ R z) (by simpa using hz)
    c f.atColour distinct F hr).mp (orderedFace_glued c t h)
  let g := F ((0,0),true)
  obtain ⟨U,hU⟩ := regular_arc_universal φ units nil hz f distinct
  obtain ⟨d,hd,hb,hu,hv⟩ := hU g (hr _)
  let ρ : Disc →ₐ[ℂ] R := { toRingHom := discEval hd, commutes' := discEval_C hd }
  apply chart_radical_vanish_of_reduced_lift z s t (U.atColour ∘ c.val) (colour_vertex_condition c U) ρ _ p hp
  intro e
  have eq : ∀ i,ρ (U.atColour i) = g.atColour i := by
    intro i
    fin_cases i
    · exact hb.symm
    · exact hu.symm
    · exact hv.symm
  have he := orderedFace_at c t h (e.1,false) e.2
  change (F (e.1,false)).atColour (c.val e)=t e at he
  rw [constant] at he
  exact (eq _).trans he

end Baxter.XYZ.Collision
