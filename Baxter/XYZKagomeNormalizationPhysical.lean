/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeNormalizationDimension
import Baxter.XYZKagomeNormalizationSpinRing
import Baxter.XYZKagomeRestrictionKernel

noncomputable section
open scoped Classical
namespace Baxter.XYZ.Collision

private theorem partition_spins {S : Type*} [Fintype S] [DecidableEq S] (c : S → Fin 3)
    (v : Fin 3 → Disc) (s : Word S) :
    v 0^counts c s 0 * v 1^counts c s 1 * v 2^counts c s 2 =
      ∏ e, if s e then v (c e) else 1 := by
  have part (j : Fin 3) : (∏ i, if c i=j ∧ s i=true then v j else 1) = v j^(counts c s j) := by
    rw [← Finset.prod_filter,Finset.prod_const]
    congr 1
    apply congrArg Finset.card
    ext i
    simp
  have split (i : S) : (if s i then v (c i) else 1) =
      (if c i=0 ∧ s i=true then v 0 else 1) * (if c i=1 ∧ s i=true then v 1 else 1) *
      (if c i=2 ∧ s i=true then v 2 else 1) := by
    generalize c i = j, s i = b
    fin_cases j <;> cases b <;> simp +decide
  simp_rw [split,Finset.prod_mul_distrib,part]

private theorem dual_expansion {S : Type*} [Fintype S] [DecidableEq S]
    (l : Module.Dual ℂ (S → ℂ)) (v : S → ℂ) : l v = ∑ s, v s * l (Pi.single s 1) := by
  have h : v = ∑ s, v s • Pi.single s 1 := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = l (∑ s, v s • Pi.single s 1) := congrArg l h
    _ = _ := by simp

variable {x y : ℕ} [NeZero x] [NeZero y] [Fact (1 < x)] [Fact (1 < y)]
variable {z : ℝ} (hz : 0 < z) {a : Fin 4 → ℂ} (A : ∀ i, Arc z (a i))

/-- Every ambient covector restricts to a tuple whose Taylor germs belong to the
physical spin subalgebra at every collision. -/
theorem restriction_glues (l : Covector x y) :
    normalizedRestriction x y z l ∈ LinearMap.ker (obstructionMap x y z hz A) := by
  apply LinearMap.mem_ker.mpr
  funext M r
  let v (s : Word (Edge x y)) : Mask (cycleCount M-1) → Disc :=
    ∏ e, if s e then spinGerm A M r e else 1
  let t (b : Mask (cycleCount M-1)) :=
    let p := Honeycomb.branchLabels x y ⟨M,b⟩
    PowerSeries.mk fun i => normalizedRestriction x y z l p.1
      (sectionMoment (x*y) i (Nat.mul_pos (NeZero.pos x) (NeZero.pos y)) (markedCoords A (p.2,r)) z hz (marked_phase A _))
  change discrepancy _ t = 0
  apply LinearMap.mem_ker.mp
  rw [ker_discrepancy,range_restrict]
  change t ∈ localRing _
  have H : t = ∑ s, PowerSeries.C (l (Pi.single s 1)) • v s := by
    funext b
    ext i
    let p := Honeycomb.branchLabels x y ⟨M,b⟩
    change PowerSeries.coeff i (PowerSeries.mk _) = _
    rw [PowerSeries.coeff_mk]
    change l (pullCounts p.1.val.val (x*y) (colour_class_card p.1.val)
      (moments (x*y) i (markedCoords A (p.2,r)))) = _
    rw [dual_expansion]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum, PowerSeries.coeff_C_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [mul_comm]
    apply congrArg (fun c : ℂ => l (Pi.single s 1) * c)
    change PowerSeries.coeff i ((markedCoords A (p.2,r) 0)^counts p.1.val.val s 0 *
      (markedCoords A (p.2,r) 1)^counts p.1.val.val s 1 *
      (markedCoords A (p.2,r) 2)^counts p.1.val.val s 2) = PowerSeries.coeff i (v s b)
    apply congrArg (PowerSeries.coeff i)
    rw [partition_spins]
    simp only [v,Finset.prod_apply]
    apply Finset.prod_congr rfl
    intro e _
    cases h : s e <;> rfl
  rw [H]
  apply (localRing _).toSubmodule.sum_mem
  intro s _
  apply (localRing _).toSubmodule.smul_mem
  apply (localRing _).prod_mem
  intro e _
  split
  · exact spinGerm_mem _ _ _ _
  · exact (localRing _).one_mem

theorem range_restriction_le_glued (x y : ℕ) [NeZero x] [NeZero y] (hx : 2 ≤ x) (hy : 2 ≤ y)
    (z : ℝ) (hz : 0 < z) (h1 : z < 1) :
    LinearMap.range (normalizedRestriction x y z) ≤ gluedSections x y hx hy z hz h1 := by
  letI : Fact (1 < x) := ⟨hx⟩
  letI : Fact (1 < y) := ⟨hy⟩
  rintro f ⟨l,rfl⟩
  exact restriction_glues hz (atlas z hz h1).arc l

/-- The colouring-product span satisfies the full matching-weight upper
bound, using its physical restriction to the normalized components. -/
theorem colouring_span_dimension_le (x y : ℕ) [NeZero x] [NeZero y] (hx : 2 ≤ x) (hy : 2 ≤ y)
    (z : ℝ) (hz : 0 < z) (h1 : z < 1) :
    Module.finrank ℂ (kagomePhaseSpan x y z) ≤ matchingWeight x y := by
  rw [← normalized_range_dimension (x:=x) (y:=y) z hz,← physical_glued_dimension x y hx hy z hz h1]
  exact Submodule.finrank_mono (range_restriction_le_glued x y hx hy z hz h1)

end Baxter.XYZ.Collision
