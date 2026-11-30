/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZHexagonCoverings
import Baxter.XYZUnorderedFace

noncomputable section
open Matrix
namespace Baxter.XYZ.Hexagon

def rimSites (i : Fin 6) : Fin 3 → Site := ![(i,false),(i+1,false),(i,true)]
def rimFace (i : Fin 6) : Face Site :=
  ⟨rimSites i,(show ∀ j,Function.Injective (rimSites j) by decide) i⟩

private theorem covering_antisymmetric (π : Equiv.Perm (Fin 6)) (i : Fin 6) (s : Word Site) :
    covering π (s ∘ Equiv.swap (π i,false) (i,true)) = -covering π s := by
  let q := Equiv.swap (π i,false) (i,true)
  let t := s ∘ q
  have off (j : Fin 6) (hj : j≠i) : epsilon (t (π j,false)) (t (j,true)) =
      epsilon (s (π j,false)) (s (j,true)) := by
    simp [t,q,Equiv.swap_apply_of_ne_of_ne,π.injective.ne hj,hj,Function.comp_apply]
  have atI : epsilon (t (π i,false)) (t (i,true)) = -epsilon (s (π i,false)) (s (i,true)) := by
    simp only [t,q,Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
    cases s (π i,false) <;> cases s (i,true) <;> simp [epsilon]
  rw [covering,covering,← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => epsilon (s (π j,false)) (s (j,true))) (Finset.mem_univ i)]
  change epsilon (t (π i,false)) (t (i,true)) * _=_
  rw [atI,neg_mul]
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  exact off j (Finset.mem_erase.mp hj).1

private theorem swap_insert {A : Type*} [DecidableEq A] (f : Face A) (a b : Fin 3)
    (s : Word A) (w : Word (Fin 3)) : insertPatch f s w ∘ Equiv.swap (f a) (f b) =
      insertPatch f s (w ∘ Equiv.swap a b) := by
  funext t
  by_cases ht : t∈Set.range f
  · obtain ⟨j,rfl⟩ := ht
    simp only [Function.comp_apply,f.injective.swap_apply,insertPatch_image]
  · have hne (i) : t≠f i := fun e => ht ⟨i,e.symm⟩
    simp only [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (hne a) (hne b)]
    simp [insertPatch,ht]

private theorem antisymmetric_kernel {A : Type*} [Fintype A] [DecidableEq A] (z : ℝ) (f : Face A)
    (a b : Fin 3) (v : Word A → ℂ) (h : ∀ w,v (w ∘ Equiv.swap (f a) (f b)) = -v w) :
    liftFace f (XYZ.h z-e z • 1) *ᵥ v =0 := by
  rw [unordered_face_rule]
  intro s p
  let g (w : Word (Fin 3)) := v (insertPatch f s w)
  have ht (w : Word (Fin 3)) : g (w ∘ Equiv.swap a b) = -g w := by
    simpa only [g,← swap_insert] using h (insertPatch f s w)
  have h0 := ht (fun _ => p)
  change g (fun _ => p) = -g (fun _ => p) at h0
  have zero : g (fun _ => p)=0 := by linear_combination h0/2
  let w (i j : Fin 3) := if j=i then p else !p
  have hw (i) : w i ∘ Equiv.swap a b = w (Equiv.swap a b i) := by
    funext j
    simp only [w,Function.comp_apply,Equiv.swap_apply_eq_iff]
  have eq := Equiv.sum_comp (Equiv.swap a b) (fun i : Fin 3 => g (w i))
  simp_rw [← hw,ht] at eq
  rw [Finset.sum_neg_distrib] at eq
  change (z:ℂ)*g (fun _ => p) + ∑ i,g (w i) = 0
  rw [zero,mul_zero,zero_add]
  linear_combination -eq/2

theorem open_hexagon_defect (z : ℝ) :
    faceSum z rimFace *ᵥ defect = (6*e z) • defect ∧ defect≠0 := by
  refine ⟨?_,defect_ne_zero⟩
  apply (show faceSum z rimFace *ᵥ defect = (Fintype.card (Fin 6)*e z) • defect ↔ _ from
    volume_energy_iff z rimFace defect).mpr
  intro i
  rw [defect,mulVec_sub]
  have hl : liftFace (rimFace i) (h z-e z • 1) *ᵥ leftCover=0 :=
    antisymmetric_kernel z _ 0 2 _ (covering_antisymmetric (Equiv.refl _) i)
  have hr : liftFace (rimFace i) (h z-e z • 1) *ᵥ rightCover=0 :=
    antisymmetric_kernel z _ 1 2 _ (covering_antisymmetric (Equiv.addRight _) i)
  rw [hl,hr,sub_zero]

end Baxter.XYZ.Hexagon
