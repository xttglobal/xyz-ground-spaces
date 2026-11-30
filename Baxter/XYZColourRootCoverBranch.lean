/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootCover
import Baxter.XYZColourRootTube

/-! The centered finite branch at large widths on a fixed compact subinterval of the massive phase. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real Set Filter Topology
open scoped ContDiff

theorem large_symmetric_root_branch {R : ℝ} (hR : 0≤R) (h1 : R<1) :
    ∃ c : ℝ, 0<c ∧ ∃ m₀ : ℕ, ∀ m≥m₀, Nonempty (SymmetricRootBranch m R c hR) := by
  obtain ⟨c,hc,small,k,estimate⟩ := large_width_root_tube hR h1
  refine ⟨c,hc,max 1 k,fun m hm => ?_⟩
  have mp : 0<m := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 k).trans hm)
  apply root_cover_branch mp hR h1 hc small
  intro p hp
  exact estimate m ((le_max_right 1 k).trans hm) mp p.1.val p.1.property p.2 hp.1 hp.2.1 hp.2.2

end Baxter.XYZ.Honeycomb.Bethe
