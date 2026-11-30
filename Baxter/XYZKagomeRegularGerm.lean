/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeEdgeGluing
import Baxter.XYZKagomeJacobian

/-! At a distinct triple, equality of the spin on one shared edge
propagates over the entire face in arbitrary local test rings. -/
noncomputable section
namespace Baxter.XYZ.Collision

variable {R : Type*} [CommRing R]

private def AffineFace.rotate {z : R} (f : AffineFace z) : AffineFace z :=
  ⟨f.u,f.v,f.b,by linear_combination f.F,by linear_combination f.G⟩

private theorem pinned_face_eq (φ : R →+* ℂ) (units : ∀ t : R,φ t≠0 → IsUnit t)
    {z : R} (hz : (φ z)^2≠1) (f g : AffineFace z)
    (hb : f.b=g.b) (hd : φ f.u ≠ φ g.v) : f=g := by
  have sum (t : AffineFace z) :
      (1-z*t.b^2)*(t.u+t.v)=(z^2-1)*t.b := by linear_combination t.G-z*t.b*t.F
  have pin : IsUnit (1-z*f.b^2) := by
    apply units
    intro h
    have hh := congrArg φ (sum f)
    simp only [map_mul,h,zero_mul,map_sub,map_pow,map_one] at hh
    have h0 : φ f.b=0 := (mul_eq_zero.mp hh.symm).resolve_left (sub_ne_zero.mpr hz)
    simp [h0] at h
  have he := sum g
  rw [←hb] at he
  have hs := pin.mul_right_inj.mp ((sum f).trans he.symm)
  have hf := g.F
  rw [←hb] at hf
  have hp : f.u*f.v=g.u*g.v := by linear_combination f.F-hf-f.b*hs
  have hu : f.u=g.u := by
    apply sub_eq_zero.mp
    apply (units (f.u-g.v) (by rw [map_sub]; exact sub_ne_zero.mpr hd)).mul_left_inj.mp
    rw [zero_mul]
    linear_combination f.u*hs-hp
  exact AffineFace.ext hb hu (by linear_combination hs-hu)

theorem regular_shared_spin (φ : R →+* ℂ) (units : ∀ t : R,φ t≠0 → IsUnit t)
    {z : R} (hz : (φ z)^2≠1) (f g : AffineFace z)
    (a : Fin 3 → ℂ) (ha : Function.Injective a)
    (hf : ∀ j,φ (f.atColour j)=a j) (hg : ∀ j,φ (g.atColour j)=a j)
    (i : Fin 3) (h : f.atColour i=g.atColour i) : f=g := by
  have h01 : φ f.b≠φ g.u := by
    change φ (f.atColour 0) ≠ φ (g.atColour 1)
    rw [hf,hg]
    exact ha.ne (by decide)
  have h12 : φ f.u≠φ g.v := by
    change φ (f.atColour 1) ≠ φ (g.atColour 2)
    rw [hf,hg]
    exact ha.ne (by decide)
  have h20 : φ f.v≠φ g.b := by
    change φ (f.atColour 2) ≠ φ (g.atColour 0)
    rw [hf,hg]
    exact ha.ne (by decide)
  fin_cases i
  · exact pinned_face_eq φ units hz f g h h12
  · have H := pinned_face_eq φ units hz f.rotate g.rotate h h20
    exact AffineFace.ext (congrArg AffineFace.v H) (congrArg AffineFace.b H) (congrArg AffineFace.u H)
  · have H := pinned_face_eq φ units hz f.rotate.rotate g.rotate.rotate h h01
    exact AffineFace.ext (congrArg AffineFace.u H) (congrArg AffineFace.v H) (congrArg AffineFace.b H)

variable {x y : ℕ} [NeZero x] [NeZero y]

theorem regular_lattice_germs (φ : R →+* ℂ) (units : ∀ t : R,φ t≠0 → IsUnit t)
    {z : R} (hz : (φ z)^2≠1) (c : Colouring x y) (a : Fin 3 → ℂ) (ha : Function.Injective a)
    (F : Vertices x y → AffineFace z) (residue : ∀ v j,φ ((F v).atColour j)=a j) :
    spinEdgeIdeal c F=⊥ ↔ ∀ v,F v=F ((0,0),true) := by
  constructor
  · intro h
    have link (u : Cell x y) (d : Fin 3) : F (u,false)=F (whiteEnd (u,d),true) := by
      apply regular_shared_spin φ units hz _ _ a ha (residue _) (residue _) (c.val (u,d))
      apply sub_eq_zero.mp
      have H : (F (u,false)).atColour (c.val (u,d)) - (F (whiteEnd (u,d),true)).atColour (c.val (u,d))
          ∈ spinEdgeIdeal c F := Ideal.subset_span ⟨(u,d),rfl⟩
      rw [h] at H
      exact H
    have white := white_assignment_constant_of_neighbours (fun w => F (w,true))
      (fun u => ⟨(link u 0).symm.trans (link u 1),(link u 1).symm.trans (link u 2)⟩)
    rintro ⟨u,p⟩
    cases p
    · exact (link u 0).trans (white _)
    · exact white _
  · intro h
    apply eq_bot_iff.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨e,rfl⟩
    change (F (e.1,false)).atColour (c.val e)-(F (whiteEnd e,true)).atColour (c.val e)=0
    rw [h (e.1,false),h (whiteEnd e,true),sub_self]

end Baxter.XYZ.Collision
