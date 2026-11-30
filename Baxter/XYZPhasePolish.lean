/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZPhaseTopology
import Mathlib.Topology.MetricSpace.Polish

noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace Baxter.XYZ

instance : PolishSpace ConditionalTriple := by
  letI : SecondCountableTopology (Fin 3 → QubitOp) := inferInstanceAs (SecondCountableTopology (Fin 3 → Bool → Bool → ℂ))
  letI : TopologicalSpace.IsCompletelyMetrizableSpace (Fin 3 → QubitOp) :=
    inferInstanceAs (TopologicalSpace.IsCompletelyMetrizableSpace (Fin 3 → Bool → Bool → ℂ))
  letI : PolishSpace (Fin 3 → QubitOp) := ⟨⟩
  exact (isCompact_range continuous_conditionals).isClosed.polishSpace

end Baxter.XYZ
