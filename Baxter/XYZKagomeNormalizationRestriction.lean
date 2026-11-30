/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeNormalizationComponents
import Baxter.XYZCountReduction
import Baxter.XYZKagomeQuotient

noncomputable section
open scoped Classical
namespace Baxter.XYZ.Collision

abbrev Normalized (x y : ℕ) (z : ℝ) := Honeycomb.Pinned x y → Module.Dual ℂ (affineSpan z (x*y))

variable {x y : ℕ} [NeZero x] [NeZero y]

/-- Each colour class has one edge above each black vertex. -/
theorem colour_class_card (c : Colouring x y) (d : Fin 3) : (colourSites c.val d).card = x*y := by
  let p (u : Cell x y) : Equiv.Perm (Fin 3) := Equiv.ofBijective (fun j => c.val (u,j))
    ⟨c.property (u,false), Finite.surjective_of_injective (c.property (u,false))⟩
  let eq : (colourSites c.val d) ≃ Cell x y :=
    { toFun := fun e => e.val.1
      invFun := fun u => ⟨(u,(p u).symm d), Finset.mem_filter.mpr ⟨Finset.mem_univ _,(p u).apply_symm_apply _⟩⟩
      left_inv := fun e => by
        apply Subtype.ext
        refine Prod.ext (by rfl) ?_
        have h : p e.val.1 e.val.2 = d := (Finset.mem_filter.mp e.property).2
        exact (p e.val.1).symm_apply_eq.mpr h.symm
      right_inv := fun _ => rfl }
  simpa [Fintype.card_prod,ZMod.card] using Fintype.card_congr eq

/-- The ambient multilinear functional restricted to the moment space of
each normalized colouring component. -/
def normalizedRestriction (x y : ℕ) [NeZero x] [NeZero y] (z : ℝ) :
    Covector x y →ₗ[ℂ] Normalized x y z where
  toFun l p := (l.comp (pullCounts p.val.val (x*y) (colour_class_card p.val))).comp (affineSpan z (x*y)).subtype
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Baxter.XYZ.Collision
