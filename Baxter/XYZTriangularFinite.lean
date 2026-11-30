/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCountReduction
import Baxter.XYZTriangularExchange

/-! Finite triangular tori. The six-site exchange reduces all kV constituents
to a symmetric tensor in each colour, so one balanced three-spin cube suffices. -/
noncomputable section
open Matrix
namespace Baxter.XYZ

def triClass {x y : ℕ} (hx : 3 ∣ x) (hy : 3 ∣ y) (k : ℕ) :
    Cell x y × Fin k → Fin 3 := triColour hx hy ∘ Prod.fst

private theorem colour_balance {x y : ℕ} [NeZero x] [NeZero y]
    (hx : 3 ∣ x) (hy : 3 ∣ y) (k : ℕ) :
    ∃ n, 3*n = x*y*k ∧ ∀ a, (colourSites (triClass hx hy k) a).card = n := by
  let c := triClass hx hy k
  let n := (colourSites c 0).card
  have H (a : Fin 3) : (colourSites c a).card = n := by
    let q : ZMod 3 := a
    obtain ⟨d,hd⟩ := ZMod.castHom_surjective hx q
    let p : Equiv.Perm (Cell x y × Fin k) :=
      (Equiv.addRight (d,(0 : ZMod y))).prodCongr (Equiv.refl (Fin k))
    have hp (i) : c (p i) = c i + a := by
      rcases i with ⟨⟨u,v⟩,b⟩
      change ZMod.castHom hx (ZMod 3) (u+d) - ZMod.castHom hy (ZMod 3) (v+0) =
        ZMod.castHom hx (ZMod 3) u - ZMod.castHom hy (ZMod 3) v + q
      rw [map_add,hd,add_zero]
      abel
    have he : (colourSites c 0).map p.toEmbedding = colourSites c a := by
      ext i
      obtain ⟨j,rfl⟩ := p.surjective i
      simp [colourSites, hp]
    rw [← he, Finset.card_map]
  refine ⟨n,?_,H⟩
  have ht := Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ c
  change (∑ a ∈ Finset.univ, (colourSites c a).card) = _ at ht
  simpa [H,nsmul_eq_mul,Fintype.card_prod,ZMod.card] using ht

/-- One origin face, with its three distinct colours in increasing order. -/
private def originFace {x y k : ℕ} (hx : 3 ∣ x) (hy : 3 ∣ y) (hk : 0 < k) :=
  triangularConstituents hx hy ((0,false),fun _ => (⟨0,hk⟩ : Fin k))

private theorem origin_colours {x y k : ℕ} (hx : 3 ∣ x) (hy : 3 ∣ y) (hk : 0 < k) (j : Fin 3) :
    triClass hx hy k (originFace hx hy hk j) = j := by
  fin_cases j <;> simp [triClass,triColour,originFace,triangularConstituents,constituentFace,
    triangularFace,triSites,Matrix.cons_val,-ZMod.castHom_apply]
  all_goals decide

/-- The complete ground eigenspace, for all triangular periods divisible by
three and all k=2S ≥ 1, in the units Jx=1+z, Jy=1-z, Jz=(z²-1)/2. -/
theorem triangular_finite : TriangularClassification := by
  intro x y _ _ hx hy k hk z hz hz'
  let c := triClass hx hy k
  obtain ⟨n,hN,hc⟩ := colour_balance hx hy k
  have hn : 0 < n := by
    have hpos := Nat.mul_pos (Nat.mul_pos (NeZero.pos x) (NeZero.pos y)) hk
    omega
  let E := pullCounts c n hc
  let C := affineSpan (z:ℂ) n
  have hmap : C.map E ≤ triangularPhaseSpan hx hy k z := by
    rw [show C = affineSpan (z:ℂ) n from rfl, affineSpan, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨a,b,t,hp,rfl⟩,rfl⟩
    apply Submodule.subset_span
    refine ⟨![slope a,slope b,slope t],(affine_phase_iff _ _ _ _).mpr hp,?_⟩
    rw [show E = pullCounts c n hc from rfl, affine_pull_product]
    congr 1
    funext i
    change slope (![a,b,t] (c i)) = ![slope a,slope b,slope t] (c i)
    generalize c i = j
    fin_cases j <;> rfl
  obtain ⟨hs,hd⟩ := symmetric_cube_classification z hz n hn
  have hground : triangularGround hx hy k z ≤ C.map E := by
    intro v hv
    rw [show C = affineSpan (z:ℂ) n from rfl, ← hs]
    exact symmetric_reduction z c n hc (originFace hx hy hk) (origin_colours hx hy hk) v
      (fun ⟨i,p⟩ ⟨j,q⟩ hij => triangular_same_colour_swap hx hy hk z hz hz' hv i j hij p q)
      (triangular_local_kernels hx hy hk z hv _)
  have hphase := triangular_span_le_ground hx hy hk z
  have heq := le_antisymm hground (hmap.trans hphase)
  refine ⟨le_antisymm (hground.trans hmap) hphase,?_⟩
  rw [heq, ← (C.equivMapOfInjective E (pullCounts_injective _ _ _)).finrank_eq]
  change Module.finrank ℂ (affineSpan (z:ℂ) n) = _
  rw [← hs,hd]
  calc
    6*n = 2*(3*n) := by omega
    _ = 2*k*(x*y) := by rw [hN]; ring

end Baxter.XYZ
