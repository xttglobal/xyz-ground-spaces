# Three-colouring products span the ground space on kagome and commensurate triangular tori along a fully anisotropic XYZ line

Paper: *Three-colouring products span the ground space on kagome and commensurate triangular tori along a fully anisotropic XYZ line* ([doi:10.5281/zenodo.24700020](https://doi.org/10.5281/zenodo.24700020)).

Julius Chandler, XTT. The results, proofs and Lean formalisation in the paper and in this repository were produced by AI systems in research directed by the author at XTT.

Lean 4 formalisation of the paper's main results. For real, nonzero, pairwise distinct exchanges with $J_xJ_y+J_yJ_z+J_zJ_x=0$ and $J_x+J_y+J_z>0$, it proves that the three-colouring product states span the full ground space of the XYZ model on every kagome torus with periods at least two and on every triangular torus with periods divisible by three, with the stated energies and dimensions, the frustration-free states of the triangular plane, and the residual entropy limits.

## Build

```sh
lake exe cache get
lake build
lake env lean Axioms.lean
```

`lake build` compiles the library `Baxter` (the root module `Baxter.lean` and the 473 modules it imports). `Axioms.lean` is not part of the default target; it prints the axioms used by each theorem in the table below. To replay every module's proofs in the Lean kernel after the build, run `lake env leanchecker -v Baxter`. `VERIFY.md` records the verification of this repository: build, axioms and kernel replay.

## Results

All declarations are in the namespace `Baxter.XYZ`. The library is named after Baxter's three-colouring problem on the honeycomb lattice, whose entropy W appears in Theorem 3.

| Result in the paper | Lean declaration | File |
| --- | --- | --- |
| Theorem 1 (kagome lattice): the colouring products span the ground eigenspace in the original axes | `kagome_physical_full_span` | `Baxter/XYZKagomeGroundCorollaries.lean` |
| Theorem 1: ground energy $E_0=-\frac{m}{2}J_\Sigma$ and the eigenspace in the original axes | `kagome_physical_axes` | `Baxter/XYZKagomePhysicalAxes.lean` |
| Theorem 1: classification on the normalized line (span, signed dimension count, labelled count) | `kagome_classification` | `Baxter/XYZKagomeClassification.lean` |
| Theorem 1: $`\dim K=\sum_M(m+1-c(M))\,2^{c(M)}`$ | `physical_kagome_dimension` | `Baxter/XYZKagomeAxesConsequences.lean` |
| Theorem 1: labelled count $P=\sum_M 2^{c(M)}$ | `honeycomb_matching_identity` | `Baxter/XYZMatchingCount.lean` |
| Theorem 2 (triangular lattice): span, $E_0=-VS^2J_\Sigma$ and $\dim K=4SV$ | `triangular_physical_axes` | `Baxter/XYZRotatedGround.lean` |
| Theorem 2: a generic choice of $4SV$ phases gives a basis | `triangular_generic_phase_basis` | `Baxter/XYZTriangularSamples.lean` |
| Theorem 2: $\langle \mathbf S_i\cdot\mathbf S_j\rangle=S^2$ at distinct sites of the same colour | `triangular_physical_correlation` | `Baxter/XYZRotatedGround.lean` |
| Theorem 2: the $O(L^{-2})$ gap bound for $L>3$ | `triangular_physical_gap_chord`, `triangular_physical_gap` | `Baxter/XYZPhysicalGap.lean` |
| Theorem 2: on the triangular plane every frustration-free state is a unique mixture of coherent products | `original_plane_mixture_iff` | `Baxter/XYZPlaneAxisMixtures.lean` |
| §3, infinite volume: extreme frustration-free states | `original_plane_extremal` | `Baxter/XYZPlaneAxisMixtures.lean` |
| §3, infinite volume: the mixtures as limits of periodic ground states, and the converse | `axes_periodic_phase_limit`, `axes_periodic_limits_ground` | `Baxter/XYZPlaneAxisTori.lean` |
| §3, infinite volume: translation-invariant minimizers of the energy density | `original_invariant_energy_minimizers` | `Baxter/XYZPlaneAxisEnergy.lean` |
| §1: reduction of the exchanges to $`(1+z,\,1-z,\,-(1-z^2)/2)`$ and the axis rotation | `physical_exchange_parameters`, `spinAxisChange_nonempty` | `Baxter/XYZExchangeUnits.lean`, `Baxter/XYZSpinAxes.lean` |
| §5: the doubled face lifts the prescribed class; deletions at other faces have zero ordinary cohomology in Čech degree $3m-3$ (marked in the paper as verified in Lean only) | `Cech.missing_single_source` | `Baxter/XYZCechMissingPair.lean` |
| §7: midpoint quadrature bound for the tangent modes (marked in the paper as verified in Lean only) | `Honeycomb.Bethe.tangent_quadrature_modes` | `Baxter/XYZColourRootTangentModes.lean` |
| §7: the nested Bethe norm at the crystal word is nonzero (the paper's argument, also verified in Lean) | `Honeycomb.Bethe.normNested_crystal` | `Baxter/XYZColourBetheNonzeroCrystal.lean` |
| Theorem 3 (rectangular entropy): $\log P(X,Y)/(2XY)\to\log W$ | `Honeycomb.honeycomb_colouring_entropy` | `Baxter/XYZResidualEntropy.lean` |
| Theorem 3: $\log\dim K(X,Y)/(3XY)\to\frac23\log W$ | `kagome_residual_entropy` | `Baxter/XYZResidualEntropy.lean` |

## Versions

- Lean toolchain: `leanprover/lean4:v4.32.0`
- mathlib: commit `81a5d257c8e410db227a6665ed08f64fea08e997`

## Licence

Apache 2.0; see `LICENSE`.
