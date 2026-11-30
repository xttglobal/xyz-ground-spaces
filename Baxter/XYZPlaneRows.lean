/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZPlaneMarginals

noncomputable section
open Matrix
namespace Baxter.XYZ

private theorem glue_swap {I J : Type*} [DecidableEq I] [DecidableEq J] (e : I ↪ J)
    (i j : I) (s : Word I) (u : Word {a : J // a∉Set.range e}) :
    (wordSplit e).symm (s ∘ Equiv.swap i j,u) =
      (wordSplit e).symm (s,u) ∘ Equiv.swap (e i) (e j) := by
  let b := (wordSplit e).symm (s,u)
  have K : wordSplit e b=(s,u) := (wordSplit e).apply_symm_apply _
  apply (wordSplit e).injective
  rw [Equiv.apply_symm_apply,wordSplit_apply]
  apply Prod.ext
  · funext x
    change s (Equiv.swap i j x) = b (Equiv.swap (e i) (e j) (e x))
    rw [e.injective.swap_apply]
    exact (congrFun (congrArg Prod.fst K) _).symm
  · funext x
    change u x = b (Equiv.swap (e i) (e j) x.val)
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => x.2 ⟨i,h.symm⟩) (fun h => x.2 ⟨j,h.symm⟩)]
    exact (congrFun (congrArg Prod.snd K) x).symm

theorem partial_swap_rows {I J : Type*} [DecidableEq I] [DecidableEq J] [Fintype J]
    (e : I ↪ J) (D : Matrix (Word J) (Word J) ℂ) (i j : I)
    (h : ∀ q, Equiv.swap (e i) (e j)∈symmetries (fun s => D s q)) (s t : Word I) :
    partialDensity e D s t=partialDensity e D (s ∘ Equiv.swap i j) t := by
  classical
  apply Finset.sum_congr rfl
  intro u _
  let b := (wordSplit e).symm (s,u)
  let q := (wordSplit e).symm (t,u)
  calc
    D b q = D (b ∘ Equiv.swap (e i) (e j)) q := h q b
    _ = D ((wordSplit e).symm (s ∘ Equiv.swap i j,u)) q :=
      congrArg (fun v => D v q) (glue_swap e i j s u).symm

/-- The strong exchange symmetry survives partial trace on each ordered
physical cylinder. Both tested constituents may belong to the same spin. -/
theorem plane_density_rows {k : ℕ} (hk : 0<k) (z : ℝ) (hz : 0<z) (hz' : z<1)
    (ω : InfiniteSpinState (Plane × Fin k)) (hω : InfiniteFrustrationFree ω z)
    {I : Type} [Fintype I] [DecidableEq I] (f : I ↪ (Plane × Fin k)) (a b : I)
    (hc : planeColour (f a).1=planeColour (f b).1) (s t : Word I) :
    ω.density f s t=ω.density f (s ∘ Equiv.swap a b) t := by
  classical
  obtain ⟨T,ha,hb,H⟩ := plane_same_colour_forced hk z hz hz' _ _ hc
  let R := T ∪ Finset.univ.image (fun i => (f i).1)
  have hi (i) : (f i).1∈R := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  let e : I ↪ (R × Fin k) := ⟨fun i => (⟨_,hi i⟩,(f i).2),
    fun _ _ h => f.injective (congrArg (patchSites R k) h)⟩
  have hr : ω.density f=partialDensity e (ω.density (patchSites R k)) :=
    ω.consistent (patchSites R k) e
  rw [hr]
  apply partial_swap_rows
  intro q
  exact H R Finset.subset_union_left _ (hω R q) _ _

end Baxter.XYZ
