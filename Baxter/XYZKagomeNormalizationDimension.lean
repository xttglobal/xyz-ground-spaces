/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeNormalizationSections
import Baxter.XYZKagomeNormalizationBranches
import Baxter.XYZKagomeNormalizationRing
import Baxter.XYZKagomeNormalizationRestriction

noncomputable section
open scoped Classical
namespace Baxter.XYZ.Collision

abbrev Obstructions (x y : ℕ) := (M : Matching x y) → Fin 4 → Jet (cycleCount M-1)

private theorem discrepancy_ext {n : ℕ} {f g : Mask n → Disc}
    (h : ∀ e k, k < n → PowerSeries.coeff k (f e) = PowerSeries.coeff k (g e)) :
    discrepancy n f = discrepancy n g := by
  funext a i
  have hc : (support a).card ≤ n := by simpa using Finset.card_le_univ (support a)
  have hi : i.val < n := i.isLt.trans_le hc
  have hv (e : Mask n) := h e i.val hi
  simp only [discrepancy,coefficients,fourier,LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
    Pi.smul_apply,map_smul,map_sum]
  simp only [hv]

variable (x y : ℕ) [NeZero x] [NeZero y] [Fact (1 < x)] [Fact (1 < y)]
variable (z : ℝ) (hz : 0 < z) {a : Fin 4 → ℂ} (A : ∀ i, Arc z (a i))

/-- Restrict symmetric polynomial sections on the pinned components to
their formal branches and read the first missing sign-character coefficients. -/
def obstructionMap : Normalized x y z →ₗ[ℂ] Obstructions x y where
  toFun l M r := discrepancy _ (fun e =>
    let p := Honeycomb.branchLabels x y ⟨M,e⟩
    PowerSeries.mk fun i => l p.1 (sectionMoment (x*y) i (Nat.mul_pos (NeZero.pos x) (NeZero.pos y))
      (markedCoords A (p.2,r)) z hz (marked_phase A _)))
  map_add' l k := by
    funext M r
    change _ = discrepancy _ _ + discrepancy _ _
    rw [← map_add]
    apply congrArg (discrepancy _)
    funext e
    ext i
    simp
  map_smul' c l := by
    funext M r
    change _ = c • discrepancy _ _
    rw [← map_smul]
    apply congrArg (discrepancy _)
    funext e
    ext i
    simp

theorem obstructionMap_surjective (ha : Function.Injective a) :
    Function.Surjective (obstructionMap x y z hz A) := by
  intro w
  choose target ht using fun M r => discrepancy_surjective _ (w M r)
  let R := x*y/2-1
  have hxy : 2 ≤ x*y := by have hx := Fact.out (p:=1<x); have hy := Fact.out (p:=1<y); nlinarith
  have hm : 2*R+2 ≤ x*y := by dsimp [R]; omega
  let jet (p : Honeycomb.Pinned x y) (j : Mark) (i : ℕ) :=
    let b := (Honeycomb.branchLabels x y).symm (p,j.1)
    PowerSeries.coeff i (target b.1 j.2 b.2)
  choose f hb hf using fun p => marked_jet_interpolation ha A R (x*y) hm (jet p)
  refine ⟨fun p => (polynomialFunctional (x*y) (f p)).comp (affineSpan z (x*y)).subtype,?_⟩
  funext M r
  rw [← ht M r]
  apply discrepancy_ext
  intro e i hi
  let p := Honeycomb.branchLabels x y ⟨M,e⟩
  change PowerSeries.coeff i (PowerSeries.mk _) = PowerSeries.coeff i (target M r e)
  rw [PowerSeries.coeff_mk]
  change polynomialFunctional (x*y) (f p.1) (moments (x*y) i (markedCoords A (p.2,r))) = _
  rw [polynomial_moment _ _ _ _ (hb _),hf _ _ _ (by
    have h := honeycomb_cycle_bound x y (Fact.out (p:=1<x)) (Fact.out (p:=1<y)) M
    dsimp [R]; omega)]
  have back : (Honeycomb.branchLabels x y).symm (p.1,p.2) = ⟨M,e⟩ := Equiv.symm_apply_apply _ _
  change (fun b : Σ M : Matching x y, Mask (cycleCount M-1) =>
    PowerSeries.coeff i (target b.1 r b.2)) ((Honeycomb.branchLabels x y).symm (p.1,p.2)) = _
  exact congrArg (fun b : Σ M : Matching x y, Mask (cycleCount M-1) =>
    PowerSeries.coeff i (target b.1 r b.2)) back

include hz in
omit [Fact (1 < x)] [Fact (1 < y)] in
theorem normalized_dimension : Module.finrank ℂ (Normalized x y z) = (x*y)*Nat.card (Colouring x y) := by
  have hs := symmetric_cube_classification z hz (x*y) (Nat.mul_pos (NeZero.pos x) (NeZero.pos y))
  have he := hs.2
  rw [hs.1] at he
  change Module.finrank ℂ (Honeycomb.Pinned x y → Module.Dual ℂ (affineSpan z (x*y))) = _
  simp only [Module.finrank_pi_fintype,Subspace.dual_finrank_eq,he,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  rw [Honeycomb.labelled_card_eq]
  simp only [Nat.card_eq_fintype_card,Nat.cast_id]
  ring

omit [Fact (1 < x)] [Fact (1 < y)] in
theorem obstruction_dimension : Module.finrank ℂ (Obstructions x y) =
    ∑ M : Matching x y, (cycleCount M-1)*2^cycleCount M := by
  change Module.finrank ℂ ((M : Matching x y) → Fin 4 → Jet (cycleCount M-1)) = _
  rw [Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro M _
  rw [Module.finrank_pi_fintype]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← (quotientEquiv _).finrank_eq, range_restrict]
  exact four_collision_dimension M

/-- Dimension obtained by imposing the Taylor gluing conditions on the
normalization sections of this kagome torus, for every smooth physical coupling. -/
theorem glued_dimension (ha : Function.Injective a) :
    Module.finrank ℂ (LinearMap.ker (obstructionMap x y z hz A)) = matchingWeight x y := by
  have h := (obstructionMap x y z hz A).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (obstructionMap_surjective x y z hz A ha),
    finrank_top,obstruction_dimension,normalized_dimension x y z hz] at h
  rw [honeycomb_matching_identity x y (Fact.out (p:=1<x)) (Fact.out (p:=1<y)),Finset.mul_sum] at h
  have sumIdentity : (∑ M : Matching x y, (cycleCount M-1)*2^cycleCount M) + matchingWeight x y =
      ∑ M : Matching x y, (x*y)*2^cycleCount M := by
    rw [matchingWeight,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro M _
    rw [← Nat.add_mul]
    have hc := honeycomb_cycle_bound x y (Fact.out (p:=1<x)) (Fact.out (p:=1<y)) M
    have hp : 0 < cycleCount M := Nat.card_pos
    congr 1
    omega
  omega

/-- Marked atlas at a smooth physical coupling, chosen from the four real roots. -/
structure Atlas (z : ℝ) where
  repeated : Fin 4 → ℂ
  injective : Function.Injective repeated
  arc : ∀ i, Arc z (repeated i)

def atlas (z : ℝ) (hz : 0 < z) (h1 : z < 1) : Atlas z := by
  let h := physical_arcs z hz h1
  exact ⟨h.choose,h.choose_spec.1,Classical.choice h.choose_spec.2⟩

/-- Finite-dimensional space of normalized physical sections that agree in
the local rings at all collision points. -/
def gluedSections (x y : ℕ) [NeZero x] [NeZero y] (hx : 2 ≤ x) (hy : 2 ≤ y)
    (z : ℝ) (hz : 0 < z) (h1 : z < 1) : Submodule ℂ (Normalized x y z) := by
  letI : Fact (1 < x) := ⟨hx⟩
  letI : Fact (1 < y) := ⟨hy⟩
  exact LinearMap.ker (obstructionMap x y z hz (atlas z hz h1).arc)

theorem physical_glued_dimension (x y : ℕ) [NeZero x] [NeZero y] (hx : 2 ≤ x) (hy : 2 ≤ y)
    (z : ℝ) (hz : 0 < z) (h1 : z < 1) :
    Module.finrank ℂ (gluedSections x y hx hy z hz h1) = matchingWeight x y := by
  letI : Fact (1 < x) := ⟨hx⟩
  letI : Fact (1 < y) := ⟨hy⟩
  exact glued_dimension x y z hz (atlas z hz h1).arc (atlas z hz h1).injective

end Baxter.XYZ.Collision
