/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeRegularGerm
import Baxter.XYZKagomeCollisionFunctor

/-! A formal disc through a regular ordered phase with prescribed first
slope. Its pullbacks realize all nilpotent deformations of that phase. -/
noncomputable section
open PowerSeries
namespace Baxter.XYZ.Collision

theorem regular_arc {z : ℂ} (hz : z^2≠1) (f : AffineFace z) (hd : f.u≠f.v) :
    ∃ F : AffineFace (PowerSeries.C z), F.b=PowerSeries.C f.b+X ∧
      constantCoeff F.u=f.u ∧ constantCoeff F.v=f.v := by
  let b : Disc := C f.b + X
  let D : Disc := 1-C z*b^2
  have sum0 : (1-z*f.b^2)*(f.u+f.v)=(z^2-1)*f.b := by linear_combination f.G-z*f.b*f.F
  have hn : 1-z*f.b^2≠0 := by
    intro h
    rw [h,zero_mul] at sum0
    have hb := (mul_eq_zero.mp sum0.symm).resolve_left (sub_ne_zero.mpr hz)
    simp [hb] at h
  have hD : constantCoeff D≠0 := by simpa [D,b] using hn
  let s := ((C z)^2-1)*b*D⁻¹
  have hs : D*s=((C z)^2-1)*b := by
    calc
      _ = (((C z)^2-1)*b)*(D * D⁻¹) := by dsimp [s]; ring
      _ = _ := by rw [PowerSeries.mul_inv_cancel _ hD,mul_one]
  have hs0 : constantCoeff s=f.u+f.v := by
    apply mul_left_cancel₀ hn
    rw [sum0]
    simpa only [D,b,map_sub,map_one,map_mul,map_pow,map_add,constantCoeff_C,constantCoeff_X,add_zero] using congrArg (constantCoeff (R:=ℂ)) hs
  let p := -(C z)-b*s
  have hp0 : constantCoeff p=f.u*f.v := by
    simp only [p,map_sub,map_neg,constantCoeff_C,map_mul,b,map_add,constantCoeff_X,add_zero,hs0]
    linear_combination -f.F
  have hc₀ : constantCoeff (s^2-4*p) = (f.u-f.v)^2 := by
    rw [map_sub,map_pow,hs0,map_mul,map_ofNat,hp0]; ring
  obtain ⟨d,hd₀,hd₂⟩ := disc_square_root _ _ (sub_ne_zero.mpr hd) hc₀
  let h : Disc := C (1/2)
  have h2 : 2*h=1 := by
    simpa only [h,map_mul,map_ofNat,map_one] using congrArg (C (R:=ℂ)) (show (2:ℂ)*(1/2)=1 by norm_num)
  let u := h*(s+d)
  let v := h*(s-d)
  have huv : u+v=s := by dsimp [u,v]; linear_combination s*h2
  have hp : u*v=p := by dsimp [u,v]; linear_combination -h^2*hd₂ + p*(2*h+1)*h2
  refine ⟨⟨b,u,v,?_,?_⟩,rfl,?_,?_⟩
  · dsimp [p] at hp
    linear_combination hp+b*huv
  · dsimp [D] at hs
    dsimp [p] at hp
    linear_combination hs+huv+(C z)*b*hp
  · simp only [u,h,map_mul,constantCoeff_C,map_add,hs0,hd₀]; ring
  · simp only [v,h,map_mul,constantCoeff_C,map_sub,hs0,hd₀]; ring

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- The same universal arc gives every deformation at this regular
point, including over nonreduced Artin test algebras. -/
theorem regular_arc_universal (φ : R →ₐ[ℂ] ℂ) (units : ∀ r : R,φ r≠0 → IsUnit r)
    (nil : ∀ r : R,φ r=0 → IsNilpotent r) {z : ℂ} (hz : z^2≠1)
    (f : AffineFace z) (hd : Function.Injective f.atColour) :
    ∃ F : AffineFace (C z), ∀ g : AffineFace (algebraMap ℂ R z),
      (∀ i,φ (g.atColour i)=f.atColour i) →
      ∃ (d : R) (hd' : IsNilpotent d), g.b=discEval hd' F.b ∧
        g.u=discEval hd' F.u ∧ g.v=discEval hd' F.v := by
  obtain ⟨F,hb,hu,hv⟩ := regular_arc hz f (hd.ne (by decide : (1:Fin 3)≠2))
  refine ⟨F,?_⟩
  intro g hg
  let d := g.b - algebraMap ℂ R f.b
  have hd0 : φ d=0 := by
    simp only [d,map_sub,AlgHom.commutes,sub_eq_zero]
    exact hg 0
  let hnil := nil d hd0
  let E : AffineFace (algebraMap ℂ R z) :=
    ⟨discEval hnil F.b,discEval hnil F.u,discEval hnil F.v,
      by simpa only [map_add,map_mul,discEval_C,map_zero] using congrArg (discEval hnil) F.F,
      by simpa only [map_add,map_mul,discEval_C,map_zero] using congrArg (discEval hnil) F.G⟩
  have hEb : E.b=discEval hnil F.b := rfl
  have hEu : E.u=discEval hnil F.u := rfl
  have hEv : E.v=discEval hnil F.v := rfl
  have hgr : ∀ i,φ (E.atColour i)=f.atColour i := by
    intro i
    fin_cases i
    · change φ E.b=f.b
      rw [hEb,discEval_residue _ φ hd0,hb,map_add,constantCoeff_C,constantCoeff_X,add_zero]
    · change φ E.u=f.u
      rw [hEu,discEval_residue _ φ hd0,hu]
    · change φ E.v=f.v
      rw [hEv,discEval_residue _ φ hd0,hv]
  have first : E.b=g.b := by rw [hEb,hb,map_add,discEval_C,discEval_X]; dsimp [d]; abel
  have eq := regular_shared_spin φ.toRingHom units (z:=algebraMap ℂ R z) (by simpa using hz)
    E g f.atColour hd hgr hg 0 first
  exact ⟨d,hnil,eq ▸ hEb,eq ▸ hEu,eq ▸ hEv⟩

end Baxter.XYZ.Collision
