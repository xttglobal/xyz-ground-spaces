/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZInfiniteState
import Baxter.XYZAlign

noncomputable section
open Matrix
open scoped ComplexOrder
namespace Baxter.XYZ

private def offPermutation {I J : Type*} (e : I ↪ J) (p : Equiv.Perm J) :
    {j : J // j ∉ Set.range e} ≃ {j : J // j ∉ Set.range (e.trans p.toEmbedding)} where
  toFun j := ⟨p j,fun ⟨i,h⟩ => j.2 ⟨i,p.injective h⟩⟩
  invFun j := ⟨p.symm j,fun ⟨i,h⟩ => j.2 ⟨i,p.eq_symm_apply.mp h⟩⟩
  left_inv _ := Subtype.ext (p.symm_apply_apply _)
  right_inv _ := Subtype.ext (p.apply_symm_apply _)

theorem partial_reindex {I J : Type*} [Fintype J] (e : I ↪ J) (p : Equiv.Perm J)
    (D : Matrix (Word J) (Word J) ℂ) (hD : ∀ a b, D (a ∘ p) (b ∘ p)=D a b) :
    partialDensity (e.trans p.toEmbedding) D=partialDensity e D := by
  classical
  let e' := e.trans p.toEmbedding
  let q := offPermutation e p
  let Q := Equiv.arrowCongr q (Equiv.refl Bool)
  have hglue (a : Word I) (t) : (wordSplit e').symm (a,Q t) ∘ p = (wordSplit e).symm (a,t) := by
    apply (wordSplit e).injective
    rw [Equiv.apply_symm_apply]
    have H := (wordSplit e').apply_symm_apply (a,Q t)
    apply Prod.ext
    · have ha := congrArg Prod.fst H
      exact ha
    · funext j
      exact congrFun (congrArg Prod.snd H) (q j) |>.trans (by simp [Q])
  ext a b
  dsimp only [partialDensity,spectatorSum,Matrix.of_apply]
  rw [← Equiv.sum_comp Q]
  apply Finset.sum_congr rfl
  intro t _
  rw [← hD, hglue,hglue]

private def rowSymmetries {J : Type*} (D : Matrix (Word J) (Word J) ℂ) : Submonoid (Equiv.Perm J) :=
  ⨅ t, symmetries (fun s => D s t)

private theorem rows_both {J : Type*} (D : Matrix (Word J) (Word J) ℂ)
    (hD : D.IsHermitian) (p : Equiv.Perm J) (hp : p∈rowSymmetries D) :
    ∀ a b, D (a ∘ p) (b ∘ p)=D a b := by
  have hh (s t : Word J) : D s t=D (s ∘ p) t := (Submonoid.mem_iInf.mp hp t) s
  intro a b
  rw [← hh a, ← hD.apply, ← hh b]
  exact hD.apply _ _

/-- Separate exchangeability follows from the elementary triangular
Hamiltonians on finite patches, for any finite lists of distinct constituents
with the same ordered colour labels. -/
theorem plane_marginal_exchange {k : ℕ} (hk : 0<k) (z : ℝ) (hz : 0<z) (hz' : z<1)
    (ω : InfiniteSpinState (Plane × Fin k)) (hω : InfiniteFrustrationFree ω z)
    {I : Type} [Fintype I] [DecidableEq I] (f g : I ↪ (Plane × Fin k))
    (hc : ∀ i, planeColour (f i).1=planeColour (g i).1) : ω.density f=ω.density g := by
  classical
  let U := Finset.univ.image f ∪ Finset.univ.image g
  have wit (a b : U) : ∃ T : Finset Plane, ∀ (R : Finset Plane), T⊆R →
      ∀ (ha : a.val.1∈R) (hb : b.val.1∈R), planeColour a.val.1=planeColour b.val.1 →
        Equiv.swap ((⟨a.val.1,ha⟩:R),a.val.2) ((⟨b.val.1,hb⟩:R),b.val.2) ∈
          rowSymmetries (ω.density (patchSites R k)) := by
    by_cases he : planeColour a.val.1=planeColour b.val.1
    · obtain ⟨T,hu,hv,H⟩ := plane_same_colour_forced hk z hz hz' _ _ he
      exact ⟨T,fun R hR _ _ _ => Submonoid.mem_iInf.mpr (fun t => H R hR _ (hω R t) _ _)⟩
    · exact ⟨∅,fun _ _ _ _ he' => (he he').elim⟩
  choose T hT using wit
  let R := U.image Prod.fst ∪ Finset.univ.biUnion (fun a => Finset.univ.biUnion (T a))
  have hin {a : Plane × Fin k} (ha : a∈U) : a.1∈R :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
  have hT' (a b : U) : T a b⊆R := by
    intro u hu
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,hu⟩⟩)
  have hf (i) : f i∈U := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hg (i) : g i∈U := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  let f' : I ↪ (R × Fin k) := ⟨fun i => (⟨(f i).1,hin (hf i)⟩,(f i).2),
    fun _ _ h => f.injective (congrArg (patchSites R k) h)⟩
  let g' : I ↪ (R × Fin k) := ⟨fun i => (⟨(g i).1,hin (hg i)⟩,(g i).2),
    fun _ _ h => g.injective (congrArg (patchSites R k) h)⟩
  let D := ω.density (patchSites R k)
  obtain ⟨p,hp,hfg⟩ := align_by_swaps f' g' (fun j => planeColour j.1.val) hc
    (rowSymmetries D) {i | patchSites R k i∈U} hf hg (fun x hx y hy h => hT
      ⟨_,hx⟩ ⟨_,hy⟩ R (hT' _ _) x.1.2 y.1.2 h)
  have eq : f'.trans p.toEmbedding = g' := Function.Embedding.ext (fun i => hfg i)
  calc ω.density f = partialDensity f' D := ω.consistent (patchSites R k) f'
       _ = partialDensity (f'.trans p.toEmbedding) D :=
         (partial_reindex f' p D (rows_both D (ω.positive _).isHermitian p hp)).symm
       _ = ω.density g := by rw [eq]; exact (ω.consistent (patchSites R k) g').symm

end Baxter.XYZ
