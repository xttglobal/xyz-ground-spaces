# Verification record

Checked on 30 November 2026 with Lean 4.32.0 and mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`, starting from a checkout with no project build files.

## Sources

SHA-256 of the sorted list of SHA-256 sums of every `.lean` file, the lakefile, `lake-manifest.json` and `lean-toolchain`: `cc868d3f46b912f6f2a5fc34eabca734ee5373afa118471fc3798d41c6752cdd`. To reproduce, run this at the repository root:

```sh
find . -path ./.lake -prune -o -type f \( -name '*.lean' -o -name 'lakefile.*' -o -name 'lake-manifest.json' -o -name 'lean-toolchain' \) -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

## Build

`lake build` succeeded (4271 jobs, including the dependencies).

## Axioms

`lake env lean Axioms.lean` reports that all 22 declarations listed there depend only on `propext`, `Classical.choice` and `Quot.sound`:

```
'Baxter.XYZ.kagome_physical_full_span' depends on axioms: [propext, Classical.choice, Quot.sound]
'Baxter.XYZ.kagome_physical_axes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Baxter.XYZ.kagome_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'Baxter.XYZ.physical_kagome_dimension' depends on axioms: [propext, Classical.choice, Quot.sound]
'Baxter.XYZ.honeycomb_matching_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Baxter.XYZ.triangular_physical_axes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Baxter.XYZ.triangular_generic_phase_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
'Baxter.XYZ.triangular_physical_correlation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Baxter.XYZ.triangular_physical_gap_chord' depends on axioms: [propext, Classical.choice, Quot.sound]
'Baxter.XYZ.triangular_physical_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Baxter.XYZ.original_plane_mixture_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Baxter.XYZ.original_plane_extremal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Baxter.XYZ.axes_periodic_phase_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Baxter.XYZ.axes_periodic_limits_ground' depends on axioms: [propext, Classical.choice, Quot.sound]
'Baxter.XYZ.original_invariant_energy_minimizers' depends on axioms: [propext, Classical.choice, Quot.sound]
'Baxter.XYZ.physical_exchange_parameters' depends on axioms: [propext, Classical.choice, Quot.sound]
'Baxter.XYZ.spinAxisChange_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'Baxter.XYZ.Cech.missing_single_source' depends on axioms: [propext, Classical.choice, Quot.sound]
'Baxter.XYZ.Honeycomb.Bethe.tangent_quadrature_modes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Baxter.XYZ.Honeycomb.Bethe.normNested_crystal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Baxter.XYZ.Honeycomb.honeycomb_colouring_entropy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Baxter.XYZ.kagome_residual_entropy' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Kernel replay

`lake env leanchecker -v Baxter` replayed all 474 project modules in the Lean kernel, exit code 0.

## Source scan

Outside comments, the project sources contain no `sorry`, `admit`, `axiom` declaration, `native_decide`, `implemented_by` or `@[extern]`.
