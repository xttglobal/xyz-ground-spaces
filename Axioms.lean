/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter

/-! Axiom check for the declarations in the README results table. Run with `lake env lean Axioms.lean`. -/

-- Theorem 1 (kagome lattice)
#print axioms Baxter.XYZ.kagome_physical_full_span
#print axioms Baxter.XYZ.kagome_physical_axes
#print axioms Baxter.XYZ.kagome_classification
#print axioms Baxter.XYZ.physical_kagome_dimension
#print axioms Baxter.XYZ.honeycomb_matching_identity

-- Theorem 2 (triangular lattice)
#print axioms Baxter.XYZ.triangular_physical_axes
#print axioms Baxter.XYZ.triangular_generic_phase_basis
#print axioms Baxter.XYZ.triangular_physical_correlation
#print axioms Baxter.XYZ.triangular_physical_gap_chord
#print axioms Baxter.XYZ.triangular_physical_gap
#print axioms Baxter.XYZ.original_plane_mixture_iff

-- Section 3, infinite volume
#print axioms Baxter.XYZ.original_plane_extremal
#print axioms Baxter.XYZ.axes_periodic_phase_limit
#print axioms Baxter.XYZ.axes_periodic_limits_ground
#print axioms Baxter.XYZ.original_invariant_energy_minimizers

-- Section 1, original exchanges and spin axes
#print axioms Baxter.XYZ.physical_exchange_parameters
#print axioms Baxter.XYZ.spinAxisChange_nonempty

-- Declarations cited by name in the paper (Sections 5 and 7)
#print axioms Baxter.XYZ.Cech.missing_single_source
#print axioms Baxter.XYZ.Honeycomb.Bethe.tangent_quadrature_modes
#print axioms Baxter.XYZ.Honeycomb.Bethe.normNested_crystal

-- Theorem 3 (rectangular entropy)
#print axioms Baxter.XYZ.Honeycomb.honeycomb_colouring_entropy
#print axioms Baxter.XYZ.kagome_residual_entropy
