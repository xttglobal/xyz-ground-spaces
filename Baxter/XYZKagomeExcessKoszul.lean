/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeKoszulExcision
import Mathlib.RingTheory.Ideal.Operations

/-! Reduction of Koszul cycles modulo their ideal detects their
homology classes for a regular presentation with redundant equations. -/
noncomputable section
namespace Baxter.XYZ.LocalKoszul

variable {R : Type*} [CommRing R]

def ReductionDetects (C : Augmented R) (I : Ideal R) :=
  ∀ x : C.V, C.D x=0 → x∈I • (⊤ : Submodule R C.V) → ∃ w,C.D w=x

private theorem resolution_detects (C : Augmented R) (I : Ideal R) (h : Resolves C I) :
    ReductionDetects C I := by
  intro x hx hm
  apply (h x hx).mp
  refine Submodule.smul_induction_on hm (fun r hr a _ => ?_) (fun a b ha hb => ?_)
  · rw [map_smul,smul_eq_mul]
    exact I.mul_mem_right _ hr
  · rw [map_add]
    exact I.add_mem ha hb

private theorem adjoin_detects (C : Augmented R) (I : Ideal R) (f : R)
    (h : ReductionDetects C I) (H : C.V →ₗ[R] C.V) (null : ∀ x,C.D (H x)+H (C.D x)=f • x) :
    ReductionDetects (C.adjoin f) I := by
  rintro ⟨x,y⟩ hxy hI
  have hx : C.D x+f • y=0 := congrArg Prod.fst hxy
  have hy : C.D y=0 := neg_eq_zero.mp (congrArg Prod.snd hxy)
  have iy : y∈ I • (⊤ : Submodule R C.V) :=
    Submodule.smul_top_le_comap_smul_top I (LinearMap.snd R C.V C.V) hI
  let l := LinearMap.fst R C.V C.V + H.comp (LinearMap.snd R C.V C.V)
  have ix : x+H y∈ I • (⊤ : Submodule R C.V) := Submodule.smul_top_le_comap_smul_top I l hI
  have hx' : C.D (x+H y)=0 := by
    rw [map_add,show C.D (H y)=f • y by simpa [hy] using null y,hx]
  obtain ⟨a,ha⟩ := h (x+H y) hx' ix
  obtain ⟨b,hb⟩ := h y hy iy
  refine ⟨(a+H b,-b),Prod.ext ?_ ?_⟩
  · change C.D (a+H b)+f • (-b)=x
    rw [map_add,ha,smul_neg]
    have e := null b
    rw [hb] at e
    rw [←e]
    abel
  · change -C.D (-b)=y
    rw [map_neg,neg_neg,hb]

/-- The exterior reduction map on all degrees is injective on Koszul
homology when the remaining generators lie in the regular tail's ideal. -/
theorem redundant_regular_detection (regular extra : List R) (hr : Regular regular)
    (he : ∀ f∈extra, f∈generated regular) :
    ReductionDetects (complex R (extra++regular)) (generated regular) := by
  have same (l : List R) (hl : ∀ f∈l,f∈generated regular) :
      generated (l++regular)=generated regular := by
    induction l with
    | nil => rfl
    | cons r l ih =>
      rw [List.cons_append,generated,ih (fun f h => hl f (List.mem_cons_of_mem _ h))]
      exact sup_eq_left.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hl _ List.mem_cons_self)))
  induction extra with
  | nil => exact resolution_detects _ _ (regular_resolution hr)
  | cons f l ih =>
    have hl : ∀ g∈l,g∈generated regular := fun g h => he g (List.mem_cons_of_mem _ h)
    have hf : f∈generated (l++regular) := (same l hl).symm ▸ he f List.mem_cons_self
    obtain ⟨H,hH⟩ := generated_null _ hf
    exact adjoin_detects _ _ f (ih hl) H hH

end Baxter.XYZ.LocalKoszul
