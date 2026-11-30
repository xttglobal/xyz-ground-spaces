/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZSeed
import Baxter.XYZLattices

noncomputable section
set_option maxHeartbeats 800000
open Matrix
namespace Baxter.XYZ

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Replace all the bits in an embedded patch, keeping the ambient spectators. -/
def insertPatch (g : ι ↪ κ) (s : Word κ) (w : Word ι) : Word κ := fun i =>
  if hi : i ∈ Set.range g then w (g.toEquivRange.symm ⟨i,hi⟩) else s i

omit [DecidableEq ι] [Fintype κ] in
@[simp] theorem insertPatch_image (g : ι ↪ κ) (s : Word κ) (w : Word ι) (i : ι) :
    insertPatch g s w (g i) = w i := by simp [insertPatch]

omit [Fintype κ] in
theorem insertPatch_overwrite (g : ι ↪ κ) (s : Word κ) (w : Word ι) (f : Face ι) (j : Triple) :
    insertPatch g s (overwrite f w j) = overwrite (f.trans g) (insertPatch g s w) j := by
  funext i
  by_cases hi : i ∈ Set.range g
  · obtain ⟨k,rfl⟩ := hi
    simp [overwrite]
  · have ht (a) : i ≠ g a := fun h => hi ⟨a,h.symm⟩
    simp [overwrite, insertPatch, ht, hi]

theorem row_entry (z : ℂ) (w : Triple → ℂ) (p : Bool) :
    (rows z *ᵥ w) p = z*w (p,p,p) + w (p,!p,!p) + w (!p,p,!p) + w (!p,!p,p) := by
  cases p <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, rows, Bool.xor,
    add_comm, add_assoc]

/-- Taking an arbitrary spectator slice carries a physical face equation
to precisely the same face equation in the patch. -/
theorem restrict_face (z : ℝ) (g : ι ↪ κ) (f : Face ι) (s : Word κ) (v : Word κ → ℂ)
    (hf : liftFace (f.trans g) (h z - e z • 1) *ᵥ v = 0) :
    liftFace f (h z - e z • 1) *ᵥ (v ∘ insertPatch g s) = 0 := by
  apply (lift_zero_iff_rows _ _ _).mpr
  intro spec
  let base := (split f).symm ((false,false,false),spec)
  have hs (j) : (split f).symm (j,spec) = overwrite f base j := by
    apply (split f).symm_apply_eq.mpr
    rw [split_overwrite]
    simp [base]
  funext p
  rw [row_entry]
  simp only [hs, Function.comp_apply, insertPatch_overwrite, Pi.zero_apply]
  exact physical_row z (f.trans g) v hf (insertPatch g s base) p

omit [DecidableEq ι] [Fintype κ] in
theorem insertPatch_original (g : ι ↪ κ) (s : Word κ) : insertPatch g s (s ∘ g) = s := by
  funext i
  by_cases hi : i ∈ Set.range g
  · obtain ⟨a,rfl⟩ := hi
    simp
  · simp [insertPatch, hi]

omit [Fintype κ] in
theorem insertPatch_swap (g : ι ↪ κ) (s : Word κ) (a b : ι) :
    insertPatch g s ((s ∘ g) ∘ Equiv.swap a b) = s ∘ Equiv.swap (g a) (g b) := by
  funext i
  by_cases hi : i ∈ Set.range g
  · obtain ⟨j,rfl⟩ := hi
    by_cases ha : j = a
    · subst j
      simp
    by_cases hb : j = b
    · subst j
      simp
    simp [Equiv.swap_apply_of_ne_of_ne, ha, hb, g.injective.ne ha, g.injective.ne hb]
  · have ht (j) : i ≠ g j := fun h => hi ⟨j,h.symm⟩
    simp [insertPatch, hi, Equiv.swap_apply_of_ne_of_ne, ht]

/-- Any ambient state obeying the four physical face equations of an embedded
seed is invariant under exchanging its two indicated constituent spins. -/
theorem embedded_exchange (z : ℝ) (hz : 0 < z) (hz' : z < 1) (g : Fin 6 ↪ κ)
    (v : Word κ → ℂ)
    (hf : ∀ t, liftFace ((seedFace t).trans g) (h z - e z • 1) *ᵥ v = 0)
    (s : Word κ) : v s = v (s ∘ Equiv.swap (g 0) (g 4)) := by
  have hswap := six_site_exchange z hz hz' (v ∘ insertPatch g s)
    (fun t => restrict_face z g _ s v (hf t)) (s ∘ g)
  simpa only [Function.comp_apply, insertPatch_original, insertPatch_swap] using hswap

end Baxter.XYZ
