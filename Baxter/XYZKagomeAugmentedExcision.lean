/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeTwoOpenDescent
import Mathlib.Tactic

/-! Direct denominator clearing in a two-open augmented Čech square with
its Koszul differential.  This applies even before passing to the
homology supported on the physical face scheme. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {R : Type*} [CommRing R]
variable {M U V W : Type*} [AddCommGroup M] [Module R M] [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

private theorem same_power_lifts (u : R) (i : M →ₗ[R] U) (q : V →ₗ[R] W)
    [IsLocalizedModule.Away u i] [IsLocalizedModule.Away u q] (y : U) (w : W) :
    ∃ n : ℕ, ∃ A : M, ∃ B : V, i A=u^n • y ∧ q B=u^n • w := by
  obtain ⟨n,A,hA⟩ := IsLocalizedModule.Away.surj i u y
  obtain ⟨m,B,hB⟩ := IsLocalizedModule.Away.surj q u w
  refine ⟨n+m,u^m • A,u^n • B,?_,?_⟩
  · rw [map_smul,←hA,add_comm n m,pow_add,mul_smul]
  · rw [map_smul,←hB,pow_add,mul_smul]

private theorem same_power_equal (u : R) (i : M →ₗ[R] U) (q : V →ₗ[R] W)
    [IsLocalizedModule.Away u i] [IsLocalizedModule.Away u q]
    {A B : M} {C D : V} (h : i A=i B) (g : q C=q D) :
    ∃ n : ℕ, u^n • A=u^n • B ∧ u^n • C=u^n • D := by
  obtain ⟨n,hn⟩ := IsLocalizedModule.Away.exists_of_eq u h
  obtain ⟨m,hm⟩ := IsLocalizedModule.Away.exists_of_eq u g
  refine ⟨n+m,?_,?_⟩
  · rw [add_comm n m,pow_add,mul_smul,mul_smul,hn]
  · rw [pow_add,mul_smul,mul_smul,hm]

/-- On the localization at one denominator the augmented square
contracts. The displayed primitives have already been cleared back
into the unlocalized square, with a common exponent. -/
theorem square_power_primitive (u : R) (i : M →ₗ[R] U) (j : M →ₗ[R] V)
    (p : U →ₗ[R] W) (q : V →ₗ[R] W) [IsLocalizedModule.Away u i] [IsLocalizedModule.Away u q]
    (d : M →ₗ[R] M) (du : U →ₗ[R] U) (dv : V →ₗ[R] V) (dw : W →ₗ[R] W)
    (comm : p.comp i=q.comp j) (ci : i.comp d=du.comp i) (cq : q.comp dv=dw.comp q)
    (x : M) (y : U) (z : V) (w : W) (hy : du y=i x) (hw : dw w=p y-q z) :
    ∃ n : ℕ, ∃ A : M, ∃ B : V, d A=u^n • x ∧ i A=u^n • y ∧ j A-dv B=u^n • z ∧ q B=u^n • w := by
  obtain ⟨n,A,B,hA,hB⟩ := same_power_lifts u i q y w
  have e₁ : i (d A)=i (u^n • x) := by
    rw [show i (d A)=du (i A) from LinearMap.congr_fun ci A,hA,map_smul,map_smul,hy]
  have e₂ : q (j A-dv B)=q (u^n • z) := by
    rw [map_sub,show q (j A)=p (i A) from (LinearMap.congr_fun comm A).symm,
      show q (dv B)=dw (q B) from LinearMap.congr_fun cq B,hA,hB,map_smul,map_smul,map_smul,hw,smul_sub]
    abel
  obtain ⟨m,hm,hk⟩ := same_power_equal u i q e₁ e₂
  refine ⟨m+n,u^m • A,u^m • B,?_,?_,?_,?_⟩
  · rw [map_smul,pow_add,mul_smul,hm]
  · rw [map_smul,hA,pow_add,mul_smul]
  · rw [map_smul,map_smul,←smul_sub,hk,pow_add,mul_smul]
  · rw [map_smul,hB,pow_add,mul_smul]

end Baxter.XYZ.Cech
