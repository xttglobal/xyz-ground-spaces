/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCollisionPoints

/-! Infinitesimal uniqueness for the physical repeated-ray phase equations.
The residue homomorphism is allowed to have nilpotents in its kernel. -/
noncomputable section
namespace Baxter.XYZ.Collision

variable {R : Type*} [CommRing R]

@[ext] structure AffineFace (z : R) where
  b : R
  u : R
  v : R
  F : z + b*u + u*v + v*b = 0
  G : b+u+v + z*b*u*v = 0

def AffineFace.gap {z : R} (t : AffineFace z) := t.u-t.v

private theorem shape (z : R) (f : AffineFace z) :
    f.gap^2 = z*(f.u*f.v)^2+(z^2-3)*(f.u*f.v)+z := by
  unfold AffineFace.gap
  linear_combination (f.u+f.v)*f.G-(1+z*f.u*f.v)*f.F

private theorem pinned_sum {z b u v : R} (h₁ : z+b*u+u*v+v*b=0)
    (h₂ : b+u+v+z*b*u*v=0) :
    (1-z*b^2)*(u+v) = (z^2-1)*b := by linear_combination h₂-z*b*h₁

private theorem pinned_products {z b u v u' v' : R} (h : IsUnit (1-z*b^2))
    (hf : z+b*u+u*v+v*b=0) (hg : b+u+v+z*b*u*v=0)
    (hf' : z+b*u'+u'*v'+v'*b=0) (hg' : b+u'+v'+z*b*u'*v'=0) :
    u+v = u'+v' ∧ u*v = u'*v' := by
  have hs := (h.mul_right_inj).mp ((pinned_sum hf hg).trans (pinned_sum hf' hg').symm)
  exact ⟨hs,by linear_combination hf - hf' - b*hs⟩

private theorem pin_factor {z b u v : ℂ} (hz : z^2≠1) (hf : z+b*u+u*v+v*b=0)
    (hg : b+u+v+z*b*u*v=0) : 1-z*b^2 ≠ 0 := by
  intro h
  have hh := pinned_sum hf hg
  rw [h,zero_mul] at hh
  have hb : b=0 := (mul_eq_zero.mp hh.symm).resolve_left (sub_ne_zero.mpr hz)
  simp [hb] at h

/-- In every local test ring with complex residue field, equality of the
singleton slopes is exactly equality of squared gaps, and equality of a
designated repeated slope is exactly equality of gaps. These are the
equations on infinitesimal as well as ordinary points of the phase curve. -/
theorem physical_collision_coordinates (φ : R →+* ℂ) (units : ∀ t : R, φ t ≠ 0 → IsUnit t)
    {z : R} (hz : φ z ≠ 0) (h1 : (φ z)^2≠1) (h9 : (φ z)^2≠9)
    (f g : AffineFace z) {A B : ℂ} (hfB : φ f.b=B) (_hgB : φ g.b=B)
    (hfu : φ f.u=A) (hfv : φ f.v=A) (hgu : φ g.u=A) (hgv : φ g.v=A)
    (hBA : B≠A) :
    (f.b = g.b ↔ f.gap^2 = g.gap^2) ∧ (f.u = g.u ↔ f.gap = g.gap) := by
  have F₀ : φ z+B*A+A*A+A*B=0 := by simpa [hfB,hfu,hfv] using congrArg φ f.F
  have G₀ : B+A+A+φ z*B*A*A=0 := by simpa [hfB,hfu,hfv] using congrArg φ f.G
  have hA : A≠0 := by rintro rfl; simp [hz] at F₀
  have H₀ : φ z*A^4+((φ z)^2-3)*A^2+φ z=0 := by
    linear_combination (1+φ z*A^2)*F₀-2*A*G₀
  have hsimple : 2*φ z*A^2+(φ z)^2-3 ≠ 0 := by
    intro h
    have he : ((φ z)^2-1)*((φ z)^2-9)=0 := by
      linear_combination (2*φ z*A^2+(φ z)^2-3)*h-4*φ z*H₀
    exact (mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h9)) he
  have h2 : IsUnit (2:R) := units 2 (by rw [map_ofNat]; norm_num)
  have same (h : f.gap^2 = g.gap^2) : f.u*f.v = g.u*g.v ∧ f.u+f.v=g.u+g.v ∧ f.b=g.b := by
    have hu : IsUnit (z*(f.u*f.v+g.u*g.v)+(z^2-3)) := units _ (by
      simp only [map_add,map_mul,map_sub,map_pow,map_ofNat,hfu,hfv,hgu,hgv]
      intro H
      exact hsimple (by linear_combination H))
    have hprod : f.u*f.v=g.u*g.v := by
      apply hu.mul_left_inj.mp
      linear_combination (shape z f).symm - (shape z g).symm + h
    have hsum : f.u+f.v=g.u+g.v := by
      have hu' : IsUnit ((f.u+f.v)+(g.u+g.v)) := units _ (by
        simp only [map_add,hfu,hfv,hgu,hgv]
        intro H
        exact hA (by linear_combination (1/4:ℂ)*H))
      apply hu'.mul_left_inj.mp
      unfold AffineFace.gap at h
      linear_combination h+4*hprod
    refine ⟨hprod,hsum,?_⟩
    have hU : IsUnit (f.u+f.v) := units _ (by simp [hfu,hfv,←two_mul,hA])
    apply hU.mul_left_inj.mp
    linear_combination f.F-g.F-hprod-g.b*hsum
  constructor
  · constructor
    · intro h
      have hu : IsUnit (1-z*f.b^2) := units _ (by simpa [hfB] using pin_factor h1 F₀ G₀)
      obtain ⟨hs,hp⟩ := pinned_products hu f.F f.G (h.symm ▸ g.F) (h.symm ▸ g.G)
      unfold AffineFace.gap
      linear_combination (f.u+f.v+g.u+g.v)*hs-4*hp
    · exact fun h => (same h).2.2
  · constructor
    · intro h
      have hu : IsUnit (1-z*f.u^2) := units _ (by
        simpa [hfu] using pin_factor h1 (show φ z+A*B+B*A+A*A=0 by linear_combination F₀)
          (show A+B+A+φ z*A*B*A=0 by linear_combination G₀))
      obtain ⟨hs,hp⟩ := pinned_products (b:=f.u) (u:=f.b) (v:=f.v) (u':=g.b) (v':=g.v)
        hu (by linear_combination f.F) (by linear_combination f.G)
        (by rw [h]; linear_combination g.F) (by rw [h]; linear_combination g.G)
      have hi : IsUnit (f.b-g.v) := units _ (by simp [hfB,hgv,sub_ne_zero.mpr hBA])
      have hv : f.v=g.v := by
        apply hi.mul_left_inj.mp
        linear_combination hp-g.v*hs
      simp [AffineFace.gap,h,hv]
    · intro h
      have hs := (same (congrArg (· ^ 2) h)).2.1
      apply h2.mul_left_inj.mp
      unfold AffineFace.gap at h
      linear_combination h+hs

def AffineFace.map {S : Type*} [CommRing S] (ψ : R →+* S) {z : R} (f : AffineFace z) :
    AffineFace (ψ z) where
  b := ψ f.b
  u := ψ f.u
  v := ψ f.v
  F := by simpa only [map_add,map_mul,map_zero] using congrArg ψ f.F
  G := by simpa only [map_add,map_mul,map_zero] using congrArg ψ f.G

/-- Equalities of physical slopes generate exactly the principal
linear and quadratic difference ideals in the local ring. -/
theorem physical_collision_ideals (φ : R →+* ℂ) (units : ∀ t : R, φ t ≠ 0 → IsUnit t)
    {z : R} (hz : φ z ≠ 0) (h1 : (φ z)^2≠1) (h9 : (φ z)^2≠9)
    (f g : AffineFace z) {A B : ℂ} (hfB : φ f.b=B) (hgB : φ g.b=B)
    (hfu : φ f.u=A) (hfv : φ f.v=A) (hgu : φ g.u=A) (hgv : φ g.v=A)
    (hBA : B≠A) :
    Ideal.span {f.b-g.b} = Ideal.span {f.gap^2-g.gap^2} ∧
      Ideal.span {f.u-g.u} = Ideal.span {f.gap-g.gap} := by
  let K := RingHom.ker φ
  have test (I : Ideal R) (hI : I ≤ K) :
      (f.b-g.b ∈ I ↔ f.gap^2-g.gap^2 ∈ I) ∧ (f.u-g.u ∈ I ↔ f.gap-g.gap ∈ I) := by
    let q := Ideal.Quotient.mk I
    let ρ := Ideal.Quotient.lift I φ hI
    have hlocal (r : R ⧸ I) (hr : ρ r≠0) : IsUnit r := by
      obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective r
      exact (units s hr).map q
    have edge := physical_collision_coordinates ρ hlocal (z:=q z) hz h1 h9
      (f.map q) (g.map q) hfB hgB hfu hfv hgu hgv hBA
    have hg (a : AffineFace z) : (a.map q).gap=q a.gap := (map_sub q _ _).symm
    rw [hg f,hg g] at edge
    simpa only [AffineFace.map,← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_pow,sub_eq_zero,q] using edge
  have compare (a b : R) (ha : φ a=0) (hb : φ b=0)
      (H : ∀ I : Ideal R, I ≤ K → (a ∈ I ↔ b ∈ I)) : Ideal.span {a}=Ideal.span {b} := by
    have ha' : Ideal.span {a} ≤ K := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha)
    have hb' : Ideal.span {b} ≤ K := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hb)
    apply le_antisymm
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ((H _ hb').mpr (Ideal.subset_span (by simp))))
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ((H _ ha').mp (Ideal.subset_span (by simp))))
  constructor
  · exact compare _ _ (by simp [hfB,hgB]) (by simp [AffineFace.gap,hfu,hfv,hgu,hgv])
      (fun I hI => (test I hI).1)
  · exact compare _ _ (by simp [hfu,hgu]) (by simp [AffineFace.gap,hfu,hfv,hgu,hgv])
      (fun I hI => (test I hI).2)

end Baxter.XYZ.Collision
