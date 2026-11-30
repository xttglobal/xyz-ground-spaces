/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZSpaces

noncomputable section
namespace Baxter.XYZ

/-- Align two injective lists, using only same-colour transpositions among the
entries of the lists. The ambient permutation group can be any submonoid. -/
theorem align_by_swaps {I A C : Type*} [Fintype I] [DecidableEq A] (f g : I ↪ A)
    (c : A → C) (hc : ∀ i, c (f i)=c (g i))
    (G : Submonoid (Equiv.Perm A)) (U : Set A) (hf : ∀ i, f i∈U) (hg : ∀ i, g i∈U)
    (hs : ∀ u∈U, ∀ v∈U, c u=c v → Equiv.swap u v∈G) :
    ∃ p∈G, ∀ i, p (f i)=g i := by
  classical
  have H (S : Finset I) : ∃ p∈G, (∀ i∈S, p (f i)=g i) ∧
      (∀ x∈U, p x∈U) ∧ (∀ x, c (p x)=c x) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,G.one_mem,by simp,fun _ h => h,fun _ => rfl⟩
    | insert i S hi ih =>
      obtain ⟨p,hp,hpts,hU,hcol⟩ := ih
      let a := p (f i)
      let b := g i
      have hab : c a=c b := (hcol (f i)).trans (hc i)
      refine ⟨Equiv.swap a b * p,G.mul_mem (hs a (hU _ (hf i)) b (hg i) hab) hp,?_,?_,?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact Equiv.swap_apply_left _ _
        · have ne : j ≠ i := fun h => hi (h ▸ hj)
          change Equiv.swap a b (p (f j))=g j
          rw [Equiv.swap_apply_of_ne_of_ne (p.injective.ne (f.injective.ne ne)) (by
            rw [hpts j hj]; exact g.injective.ne ne),hpts j hj]
      · intro x hx
        change Equiv.swap a b (p x)∈U
        by_cases ha : p x=a
        · simpa [ha] using hg i
        by_cases hb : p x=b
        · simpa [hb] using hU _ (hf i)
        simpa [Equiv.swap_apply_of_ne_of_ne ha hb] using hU x hx
      · intro x
        change c (Equiv.swap a b (p x))=c x
        rw [← hcol x]
        by_cases ha : p x=a
        · simpa [ha] using hab.symm
        by_cases hb : p x=b
        · simpa [hb] using hab
        rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  obtain ⟨p,hp,he,_,_⟩ := H Finset.univ
  exact ⟨p,hp,fun j => he j (Finset.mem_univ j)⟩

end Baxter.XYZ
