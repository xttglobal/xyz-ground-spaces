/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeSubsetKoszul
import Baxter.XYZKagomeSquareExcision
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-! Acyclicity of the two-open square in physical subset coordinates. -/
noncomputable section
namespace Baxter.XYZ.LocalKoszul

variable {k : ℕ} {R : Type*} [CommRing R]

def arrayLinear (f : Fin k → R) : ExteriorArray k R →ₗ[R] ExteriorArray k R :=
    (arrayEquiv f).symm.toLinearMap.comp ((arrayComplex f).D.comp (arrayEquiv f).toLinearMap)

theorem arrayLinear_apply (f : Fin k → R) (v : ExteriorArray k R) : arrayLinear f v=arrayD f v := by
  change (arrayEquiv f).symm ((arrayComplex f).D (arrayEquiv f v))=_
  rw [arrayEquiv_d,LinearEquiv.symm_apply_apply]

private theorem array_bezout (f : Fin k → R) (u v : R) (n m : ℕ)
    (unit : generated (List.ofFn f) ⊔ Ideal.span {u^n,v^m}=⊤) :
    ∃ a b : R,∃ H : ExteriorArray k R →ₗ[R] ExteriorArray k R,∀ t,
      arrayLinear f (H t)+H (arrayLinear f t)=(1-a*u^n-b*v^m) • t := by
  have h := bezout_homotopy (List.ofFn f) u v n m unit
  rw [←arrayComplex_eq] at h
  obtain ⟨a,b,H,hh⟩ := h
  let E := arrayEquiv f
  refine ⟨a,b,E.symm.toLinearMap.comp (H.comp E.toLinearMap),fun t => E.injective ?_⟩
  rw [map_add,map_smul]
  change E (E.symm ((arrayComplex f).D (E (E.symm (H (E t))))))+
    E (E.symm (H (E (E.symm ((arrayComplex f).D (E t))))))=_
  simp only [LinearEquiv.apply_symm_apply]
  exact hh (E t)

section Rings

variable {A B : Type*} [CommRing A] [CommRing B]

theorem arrayD_map (g : A →+* B) (f : Fin k → A) (v : ExteriorArray k A) :
    (fun s => g (arrayD f v s))=arrayD (g ∘ f) (fun s => g (v s)) := by
  funext s
  simp only [arrayD,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i∈s <;> simp [h,arrayTerm]

end Rings

variable {U V W : Type*} [CommRing U] [CommRing V] [CommRing W]
variable [Algebra R U] [Algebra R V] [Algebra R W]

def arrayMap {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (g : A →ₐ[R] B) :
    ExteriorArray k A →ₗ[R] ExteriorArray k B := LinearMap.pi (fun s => g.toLinearMap.comp (LinearMap.proj s))

theorem array_localization {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (u : R) (g : A →ₐ[R] B) [IsLocalizedModule.Away u g.toLinearMap] :
    IsLocalizedModule.Away u (arrayMap (k:=k) g) := by
  unfold arrayMap
  infer_instance

theorem array_square_exact (f : Fin k → R) (u v : R)
    (unit : ∀ n m : ℕ,generated (List.ofFn f) ⊔ Ideal.span {u^n,v^m}=⊤)
    (i : R →ₐ[R] U) (j : R →ₐ[R] V) (p : U →ₐ[R] W) (q : V →ₐ[R] W)
    [IsLocalizedModule.Away u i.toLinearMap] [IsLocalizedModule.Away v j.toLinearMap]
    [IsLocalizedModule.Away v p.toLinearMap] [IsLocalizedModule.Away u q.toLinearMap]
    (comm : p.comp i=q.comp j)
    (x : ExteriorArray k R) (y : ExteriorArray k U) (z : ExteriorArray k V) (w : ExteriorArray k W)
    (hx : arrayD f x=0) (hy : arrayD (i ∘ f) y=arrayMap i x) (hz : arrayD (j ∘ f) z=arrayMap j x)
    (hw : arrayD (p ∘ i ∘ f) w=arrayMap p y-arrayMap q z) :
    ∃ A B E F, arrayD f A=x ∧ arrayMap i A-arrayD (i ∘ f) B=y ∧ arrayMap j A-arrayD (j ∘ f) E=z ∧
      arrayMap q E-arrayMap p B+arrayD (p ∘ i ∘ f) F=w := by
  letI := array_localization (k:=k) u i
  letI := array_localization (k:=k) v j
  letI := array_localization (k:=k) v p
  letI := array_localization (k:=k) u q
  let D := arrayLinear f
  let Y := (arrayLinear (i ∘ f)).restrictScalars R
  let Z := (arrayLinear (j ∘ f)).restrictScalars R
  let T := (arrayLinear (p ∘ i ∘ f)).restrictScalars R
  have HD (a) : D a=arrayD f a := arrayLinear_apply _ _
  have HY (a) : Y a=arrayD (i ∘ f) a := arrayLinear_apply _ _
  have HZ (a) : Z a=arrayD (j ∘ f) a := arrayLinear_apply _ _
  have HT (a) : T a=arrayD (p ∘ i ∘ f) a := arrayLinear_apply _ _
  have tr : p ∘ i ∘ f=q ∘ j ∘ f := funext (fun t => AlgHom.congr_fun comm (f t))
  have ci : (arrayMap (k:=k) i).comp D=Y.comp (arrayMap i) := by
    apply LinearMap.ext
    intro a
    rw [LinearMap.comp_apply,LinearMap.comp_apply,HD,HY]
    exact arrayD_map i.toRingHom f a
  have cj : (arrayMap (k:=k) j).comp D=Z.comp (arrayMap j) := by
    apply LinearMap.ext
    intro a
    rw [LinearMap.comp_apply,LinearMap.comp_apply,HD,HZ]
    exact arrayD_map j.toRingHom f a
  have cp : (arrayMap (k:=k) p).comp Y=T.comp (arrayMap p) := by
    apply LinearMap.ext
    intro a
    rw [LinearMap.comp_apply,LinearMap.comp_apply,HY,HT]
    exact arrayD_map p.toRingHom (i ∘ f) a
  have cq : (arrayMap (k:=k) q).comp Z=T.comp (arrayMap q) := by
    apply LinearMap.ext
    intro a
    rw [LinearMap.comp_apply,LinearMap.comp_apply,HZ,HT,tr]
    exact arrayD_map q.toRingHom (j ∘ f) a
  have E := Cech.endomorphism_square_exact D u v (fun n m => array_bezout f u v n m (unit n m))
    (arrayMap i) (arrayMap j) (arrayMap p) (arrayMap q) Y Z T
    (LinearMap.ext fun a => funext fun s => AlgHom.congr_fun comm (a s)) ci cj cp cq x y z w
    ((HD x).trans hx) ((HY y).trans hy) ((HZ z).trans hz) ((HT w).trans hw)
  simpa only [HD,HY,HZ,HT] using E

end Baxter.XYZ.LocalKoszul
