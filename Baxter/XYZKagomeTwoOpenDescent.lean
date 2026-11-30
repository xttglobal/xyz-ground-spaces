/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Module.LocalizedModule.Away
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.LinearAlgebra.Prod

/-! Čech excision on two principal affine opens by clearing denominators. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {R : Type*} [CommRing R]
variable {M U V W : Type*} [AddCommGroup M] [Module R M] [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

private theorem section_form {T : Type*} [AddCommGroup T] [Module R T] {a b r s : R} (h : a*r+b*s=1) (x : T) :
      a • (r • x)+b • (s • x)=x := by rw [←mul_smul,←mul_smul,←add_smul,h,one_smul]

/-- The localization square gives an exact augmented two-chart complex
over the coordinate ring of the zero locus. -/
theorem two_open_exact {u v : R} (units : IsCoprime u v)
    (i : M →ₗ[R] U) (j : M →ₗ[R] V) (p : U →ₗ[R] W) (q : V →ₗ[R] W)
    [IsLocalizedModule.Away u i] [IsLocalizedModule.Away v j]
    [IsLocalizedModule.Away v p] [IsLocalizedModule.Away u q]
    (comm : p.comp i = q.comp j) :
    Function.Injective (i.prod j) ∧
    (∀ x : U, ∀ y : V, p x = q y ↔ ∃ m : M, i m=x ∧ j m=y) ∧
    ∀ w : W, ∃ x : U, ∃ y : V, p x-q y=w := by
  have comm' (x : M) : p (i x) = q (j x) := LinearMap.congr_fun comm x

  constructor
  · intro x y he
    have hI := congrArg Prod.fst he
    have hJ := congrArg Prod.snd he
    obtain ⟨n,hn⟩ := IsLocalizedModule.Away.exists_of_eq u (show i x=i y from hI)
    obtain ⟨m,hm⟩ := IsLocalizedModule.Away.exists_of_eq v (show j x=j y from hJ)
    obtain ⟨a,b,hab⟩ := (units.pow : IsCoprime (u^n) (v^m))
    calc
      x = a • (u^n • x)+b • (v^m • x) := (section_form hab x).symm
      _ = _ := by rw [hn,hm,section_form hab]
  constructor
  · intro x y
    constructor
    · intro he
      obtain ⟨n,m,hm⟩ := IsLocalizedModule.Away.surj i u x
      have hq : q (j m) = q (u^n • y) := by rw [←comm',← hm,map_smul,he,map_smul]
      obtain ⟨k,hk⟩ := IsLocalizedModule.Away.exists_of_eq u hq
      obtain ⟨t,l,hl⟩ := IsLocalizedModule.Away.surj j v y
      have hp : p (i l) = p (v^t • x) := by rw [comm',←hl,map_smul,map_smul,he]
      obtain ⟨s,hs⟩ := IsLocalizedModule.Away.exists_of_eq v hp
      obtain ⟨a,b,hab⟩ := (units.pow : IsCoprime (u^(k+n)) (v^(s+t)))
      refine ⟨a • (u^k • m) + b • (v^s • l),?_,?_⟩
      · simpa only [map_add,map_smul,←hm,hs,pow_add,mul_smul] using section_form hab x
      · simpa only [map_add,map_smul,←hl,hk,pow_add,mul_smul] using section_form hab y
    · rintro ⟨m,rfl,rfl⟩
      exact comm' m
  · intro w
    obtain ⟨a,x,hx⟩ := IsLocalizedModule.Away.surj p v w
    obtain ⟨b,y,hy⟩ := IsLocalizedModule.Away.surj q u w
    obtain ⟨r,s,h⟩ := (units.pow : IsCoprime (u^b) (v^a))
    refine ⟨s • x,-r • y,?_⟩
    rw [map_smul,map_smul,←hx,←hy,neg_smul,sub_neg_eq_add,add_comm]
    exact section_form h w

end Baxter.XYZ.Cech
