/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourPaddingBound
import Baxter.XYZColourCriticalPressure

noncomputable section
namespace Baxter.XYZ.Honeycomb

/-- The geometric hexagon insertion supplies the finite crystalline
cylinder bound at every positive strip width divisible by three. -/
theorem crystal_tile_bound (k : ℕ) [NeZero (3*k)] : crystalTileBound k :=
  physical_crystal_tile_bound k

end Baxter.XYZ.Honeycomb

