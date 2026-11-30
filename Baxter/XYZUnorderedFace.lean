/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZExchange

noncomputable section
open Matrix
namespace Baxter.XYZ
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem insert_face_bits (f : Face ι) (s : Word ι) (w : Word (Fin 3)) :
    insertPatch f s w = overwrite f s (w 0,w 1,w 2) := by
  funext i
  by_cases h : i ∈ Set.range f
  · obtain ⟨a,rfl⟩ := h
    fin_cases a <;> simp [overwrite, f.injective.eq_iff]
  · have he (a) : i ≠ f a := fun h' => h ⟨a,h'.symm⟩
    simp [insertPatch, overwrite, h, he]

def faceRule (z : ℂ) (f : Face ι) (v : Word ι → ℂ) : Prop :=
  ∀ s p, z*v (insertPatch f s fun _ => p) +
    (∑ a, v (insertPatch f s fun j => if j = a then p else !p)) = 0

theorem unordered_face_rule (z : ℝ) (f : Face ι) (v : Word ι → ℂ) :
    liftFace f (h z - e z • 1) *ᵥ v = 0 ↔ faceRule z f v := by
  constructor
  · intro hv s p
    simpa [Fin.sum_univ_three, insert_face_bits, add_assoc] using physical_row z f v hv s p
  · intro hv
    apply (lift_zero_iff_rows _ _ _).2
    intro spec
    let s := (split f).symm ((false,false,false),spec)
    have hs (j) : (split f).symm (j,spec) = overwrite f s j := by
      apply (split f).symm_apply_eq.mpr
      rw [split_overwrite]
      simp [s]
    funext p
    have hp := hv s p
    rw [row_entry]
    simp only [hs,Pi.zero_apply]
    simpa [Fin.sum_univ_three, insert_face_bits, add_assoc] using hp

omit [Fintype ι] in
theorem insert_relabel (f g : Face ι) (π : Equiv.Perm (Fin 3)) (h : ∀ j, g j = f (π j))
    (s : Word ι) (w : Word (Fin 3)) : insertPatch g s (w ∘ π) = insertPatch f s w := by
  funext i
  by_cases hi : i ∈ Set.range g
  · obtain ⟨j,rfl⟩ := hi
    rw [insertPatch_image,h,insertPatch_image,Function.comp_apply]
  · have hi' : i ∉ Set.range f := by
      rintro ⟨j,rfl⟩
      exact hi ⟨π.symm j,by simp [h]⟩
    simp [insertPatch, hi, hi']

theorem relabel_face {f g : Face ι} (π : Equiv.Perm (Fin 3)) (he : ∀ j, g j = f (π j))
    (z : ℝ) (v : Word ι → ℂ) (h : liftFace f (XYZ.h z - e z • 1) *ᵥ v = 0) :
    liftFace g (XYZ.h z - e z • 1) *ᵥ v = 0 := by
  rw [unordered_face_rule] at h ⊢
  intro s p
  have hconst := insert_relabel f g π he s (fun _ => p)
  have hterm (a : Fin 3) :
      insertPatch g s (fun j => if j=a then p else !p) =
        insertPatch f s (fun j => if j=π a then p else !p) := by
    simpa only [Function.comp_def, Equiv.apply_eq_iff_eq] using
      insert_relabel f g π he s (fun j => if j=π a then p else !p)
  simp_rw [hterm]
  rw [show insertPatch g s (fun _ => p) = _ from hconst,
    Equiv.sum_comp π (fun a => v (insertPatch f s fun j => if j=a then p else !p))]
  exact h s p

end Baxter.XYZ
