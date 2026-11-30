/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheAuxiliary

/-! Transport of a linear terminal functional across reorderings of
an entire nested coefficient tensor. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
variable {K : Type*} [Field K]

def collect {V : Type*} [AddCommGroup V] [Module K V] (vs : List K) (f : List (Fin 2) → K)
    (T : Rapidities K → V) : V := overColours vs (fun xs => f (colourWord xs) • T xs)

theorem collect_map {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (L : V →ₗ[K] W) (vs : List K) (f : List (Fin 2) → K) (T : Rapidities K → V) :
    L (collect vs f T)=collect vs f (fun xs => L (T xs)) := by
  have e := overColours_linear L.toAddMonoidHom vs (fun xs => f (colourWord xs) • T xs)
  change L (collect vs f T)=overColours vs (fun xs => L (f (colourWord xs) • T xs)) at e
  simpa only [map_smul,collect] using e

theorem collect_congr {V : Type*} [AddCommGroup V] [Module K V] (vs : List K) (f : List (Fin 2) → K)
    (T U : Rapidities K → V) (h : ∀ xs,xs.map Prod.fst=vs → T xs=U xs) : collect vs f T=collect vs f U :=
  overColours_congr vs _ _ (fun xs e => congrArg (f (colourWord xs) • ·) (h xs e))

theorem collect_smul {V : Type*} [AddCommGroup V] [Module K V] (vs : List K) (f : List (Fin 2) → K)
    (a : K) (T : Rapidities K → V) : collect vs f (fun xs => a • T xs)=a • collect vs f T :=
  (collect_map (a • (LinearMap.id : Module.End K V)) vs f T).symm

theorem collect_apply (vs : List K) (f : List (Fin 2) → K) (T : Rapidities K → (K → K) →ₗ[K] Wave K) (h : K → K) :
    (collect vs f T) h=collect vs f (fun xs => T xs h) :=
  collect_map (LinearMap.applyₗ (R:=K) (M₂:=Wave K) h) vs f T

/-- If two physical creation tensors agree in every length, their projected
normal orderings agree for each terminal label, with arbitrary scalar weights. -/
theorem tensor_transport (s : K) (n : ℕ) (vs ws : List K) (f g : List (Fin 2) → K)
    (T : ℕ → Rapidities K → (K → K) →ₗ[K] Wave K) (D : Module.End K (Wave K)) (side : Bool)
    (r : K → K) (S : Finset K) (ri : Set.InjOn r S) (P : K) (hp : P≠0)
    (actual : ∀ m xs,xs.map Prod.fst=vs ∨ xs.map Prod.fst=ws →
      T (n+m) xs 1=D (creationWord s (n+m) xs))
    (read : ∀ m xs,xs.map Prod.fst=vs ∨ xs.map Prod.fst=ws →
      inspect side m (T (n+m) xs 1)=P^m • T n xs (fun z => r z^m))
    (locality : ∀ xs,xs.map Prod.fst=vs ∨ xs.map Prod.fst=ws →
      ∀ h l,(∀ z∈S,h z=l z) → T n xs h=T n xs l)
    (equality : ∀ N,tensorWord s N vs f=tensorWord s N ws g)
    (h : K → K) :
    collect vs f (fun xs => T n xs h)=collect ws g (fun xs => T n xs h) := by
  let L := collect vs f (T n)-collect ws g (T n)
  have E (l : K → K) : L l=collect vs f (fun xs => T n xs l)-collect ws g (fun xs => T n xs l) := by
    simp only [L,LinearMap.sub_apply,collect_apply]
  apply sub_eq_zero.mp
  rw [←E]
  apply terminal_interpolation L S r ri
  · intro h l eq
    rw [E,E,collect_congr vs f _ _ (fun xs hx => locality xs (Or.inl hx) h l eq),
      collect_congr ws g _ _ (fun xs hx => locality xs (Or.inr hx) h l eq)]
  · intro m
    have A : collect vs f (fun xs => T (n+m) xs 1)=collect ws g (fun xs => T (n+m) xs 1) := by
      rw [collect_congr vs f _ _ (fun xs hx => actual m xs (Or.inl hx)),
        collect_congr ws g _ _ (fun xs hx => actual m xs (Or.inr hx)),←collect_map,←collect_map]
      exact congrArg D (equality (n+m))
    have H := congrArg (inspect side m) A
    rw [collect_map,collect_map,collect_congr vs f _ _ (fun xs hx => read m xs (Or.inl hx)),
      collect_congr ws g _ _ (fun xs hx => read m xs (Or.inr hx)),collect_smul,collect_smul] at H
    rw [E,sub_eq_zero]
    exact (smul_right_injective _ (pow_ne_zero _ hp)) H

end Baxter.XYZ.Honeycomb.Bethe
