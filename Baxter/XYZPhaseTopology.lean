/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZConditionalTopology
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

noncomputable section
open Matrix MeasureTheory BoundedContinuousFunction
open scoped BoundedContinuousFunction Matrix.Norms.Elementwise
namespace Baxter.XYZ

/-- Common compact ambient space for triples reconstructed from measurement
frequencies. The phase-support condition selects the physical pure triples. -/
abbrev ConditionalTriple := Set.range conditionalSpin

theorem continuous_conditionals : Continuous conditionalSpin :=
  continuous_pi fun c => continuous_pi fun a => continuous_pi fun b => conditional_continuous c a b

instance : CompactSpace ConditionalTriple := isCompact_iff_compactSpace.mp (isCompact_range continuous_conditionals)

instance : MeasurableSpace ConditionalTriple := borel _
instance : BorelSpace ConditionalTriple := ⟨rfl⟩

theorem continuous_phase_entry (c : Fin 3) (s t : Bool) :
    Continuous (fun D : ConditionalTriple => D.val c s t) :=
  ((continuous_apply c).comp (continuous_subtype_val : Continuous (fun D : ConditionalTriple => D.val))).matrix_elem s t

end Baxter.XYZ
