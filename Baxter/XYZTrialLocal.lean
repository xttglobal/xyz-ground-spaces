/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZTrialVectors
import Baxter.XYZGapTangent
import Baxter.XYZLattices

noncomputable section
open Matrix
namespace Baxter.XYZ
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem off_face_variation (z : ℝ) (f : Face I) (u b : I → Spinor) (i : I) (hi : i∉Set.range f)
    (hp : Phase z (u (f 0)) (u (f 1)) (u (f 2))) :
    liftFace f (h z-e z • 1) *ᵥ oneDefect u b i=0 := by
  apply lift_product
  have hne (j) : f j ≠ i := fun he => hi ⟨j,he⟩
  simpa [Function.update_of_ne (hne _)] using hp

private theorem defect_apply (z : ℝ) (f : Face I) (u b : I → Spinor) (j : Fin 3) (s : Word I) :
    (liftFace f (h z-e z • 1) *ᵥ oneDefect u b (f j)) s =
      (∏ k : Outside f, u k (s k)) *
      ((h z-e z • 1) *ᵥ tensor3 ((Function.update (u ∘ f) j (b (f j))) 0)
        ((Function.update (u ∘ f) j (b (f j))) 1)
        ((Function.update (u ∘ f) j (b (f j))) 2)) (split f s).1 := by
  rw [oneDefect,lift_product_apply]
  have hs (k : Outside f) : k.val≠f j := fun he => k.2 ⟨j,he.symm⟩
  have ha (a : Fin 3) : Function.update u (f j) (b (f j)) (f a) =
      Function.update (u ∘ f) j (b (f j)) a := by
    by_cases h : a=j
    · simp [h]
    · simp [Function.update_of_ne (f.injective.ne h),Function.update_of_ne h]
  simp only [Function.update_of_ne (hs _),ha]

theorem local_tangent_sum (z : ℝ) (hz : 0≤z) (c : I → Fin 3) (f : Face I)
    (hc : Function.Injective (c ∘ f)) (hp : Phase z (gapSpinors z (c (f 0)))
      (gapSpinors z (c (f 1))) (gapSpinors z (c (f 2)))) :
    ∑ i, (liftFace f (h z-e z • 1) *ᵥ oneDefect (gapSpinors z ∘ c) (gapTangents z ∘ c) i)=0 := by
  let u := gapSpinors z ∘ c
  let b := gapTangents z ∘ c
  let L := liftFace f (h z-e z • 1)
  have hs : (∑ j, L *ᵥ oneDefect u b (f j)) = ∑ i, L *ᵥ oneDefect u b i := by
    rw [← Finset.sum_map (f:=fun i => L *ᵥ oneDefect u b i) Finset.univ f]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    exact off_face_variation z f u b i (fun ⟨j,h⟩ => hi (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,h⟩)) hp
  rw [← hs]
  funext s
  simp only [Finset.sum_apply, L,defect_apply, ← Finset.mul_sum]
  have ht := faceTangentAt_shifted hz (hc.ne (by decide : (0:Fin 3)≠1))
    (hc.ne (by decide : (1:Fin 3)≠2)) (hc.ne (by decide : (2:Fin 3)≠0))
  have hh := congrFun ht (split f s).1
  simp only [faceTangentAt,Matrix.mulVec_add,Pi.add_apply,Pi.zero_apply,Function.comp_apply] at hh
  simp [Fin.sum_univ_three,Function.update,u,b,hh] 

end Baxter.XYZ
