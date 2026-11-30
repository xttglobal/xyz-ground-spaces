/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZInfiniteState

noncomputable section
open scoped Classical
namespace Baxter.XYZ

theorem product_split {I J : Type*} [Fintype I] [Fintype J] (e : I ↪ J)
    (u : J → Spinor) (s : Word J) :
    productVector u s = productVector (u ∘ e) (wordSplit e s).1 *
      ∏ j : {j // j∉Set.range e}, u j ((wordSplit e s).2 j) := by
  classical
  change (∏ j,u j (s j))=_
  rw [← Fintype.prod_subtype_mul_prod_subtype (·∈Set.range e)]
  congr 1
  letI : Fintype (Set.range e) := Subtype.fintype _
  exact (Equiv.prod_comp e.toEquivRange (fun j => u j.val (s j.val))).symm

end Baxter.XYZ
