/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeChartAugmentation
import Baxter.XYZKagomeNormalizationDimension
import Baxter.XYZKagomeNormalizationSpinCompletion

/-! Polynomial representatives of the component sections, and
simultaneous finite-jet interpolation at a physical collision. -/
noncomputable section
open MvPolynomial Baxter.XYZ.Honeycomb
namespace Baxter.XYZ.Collision

variable {x y : ℕ} [NeZero x] [NeZero y] {z : ℝ}

theorem component_section_lift (c : Pinned x y) (l : Module.Dual ℂ (affineSpan z (x*y))) :
    ∃ f : Covector x y, normalizedRestriction x y z f c=l := by
  let i := (pullCounts c.val.val (x*y) (colour_class_card c.val)).comp (affineSpan z (x*y)).subtype
  have hi : Function.Injective i := (pullCounts_injective _ _ _).comp Subtype.val_injective
  exact LinearMap.dualMap_surjective_of_injective hi l

private def extendMoment {m : ℕ} (l : Module.Dual ℂ (affineSpan z m)) :
    Module.Dual ℂ (Box m → ℂ) :=
  (LinearMap.dualMap_surjective_of_injective (affineSpan z m).injective_subtype l).choose

private theorem extendMoment_of_mem {m : ℕ} (l : Module.Dual ℂ (affineSpan z m))
    (a : affineSpan z m) : extendMoment l a.val=l a :=
  LinearMap.congr_fun (LinearMap.dualMap_surjective_of_injective (affineSpan z m).injective_subtype l).choose_spec a

/-- Coefficient of the homogeneous count monomial on the indicated chart.
At the reciprocal chart the three down-spin counts become their complements. -/
def componentSection (s : Bool) (l : Module.Dual ℂ (affineSpan z (x*y))) : ChartRing x y :=
  let m := x*y
  let power (d : ℕ) := if s then m-d else d
  let T (i : Fin 3) : ChartRing x y := X (honeycombFace (0,false) i)
  ∑ j : Box m, C (extendMoment l ((Pi.basisFun ℂ (Box m)) j)) *
    (T 0^power j.1.val * T 1^power j.2.1.val * T 2^power j.2.2.val)

omit [NeZero x] [NeZero y] in
/-- On an affine phase a component polynomial evaluates to its
prescribed functional on that phase moment. -/
theorem componentSection_at_phase (c : Pinned x y) (l : Module.Dual ℂ (affineSpan z (x*y)))
    (u v w : ℂ) (h : AffinePhase z u v w) :
    aeval (fun e => ![u,v,w] (c.val.val e)) (componentSection false l) =
      l ⟨affineMoments (x*y) u v w,Submodule.subset_span ⟨u,v,w,h,rfl⟩⟩ := by
  let m : affineSpan z (x*y) := ⟨affineMoments (x*y) u v w,Submodule.subset_span ⟨u,v,w,h,rfl⟩⟩
  change _ = l m
  rw [←extendMoment_of_mem l m]
  have expansion := congrArg (extendMoment l) ((Pi.basisFun ℂ (Box (x*y))).sum_repr m.val)
  rw [←expansion]
  simp only [componentSection,Bool.false_eq_true,if_false,map_sum,map_mul,aeval_C,map_pow,aeval_X,
    c.property,Pi.basisFun_repr,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

variable [Fact (1<x)] [Fact (1<y)] (hz : 0<z) {a : Fin 4 → ℂ} (A : ∀ i, Arc z (a i))

private def branchSeries (l : Normalized x y z) (M : Matching x y) (k : Fin 4)
    (b : Mask (cycleCount M-1)) : Disc :=
  let p := (branchEquiv M b).val
  PowerSeries.mk fun i => l p.1 (sectionMoment (x*y) i (Nat.mul_pos (NeZero.pos x) (NeZero.pos y))
    (markedCoords A (p.2,k)) z hz (marked_phase A _))

set_option maxHeartbeats 1200000 in
theorem componentSection_branch (l : Normalized x y z) (M : Matching x y) (k : Fin 4)
    (b : Mask (cycleCount M-1)) :
    aeval (fun e => spinGerm A M k e b) (componentSection false (l (branchEquiv M b).val.1)) =
      branchSeries hz A l M k b := by
  let p := (branchEquiv M b).val
  let v := markedCoords A (p.2,k)
  have root (d : Fin 3) : spinGerm A M k (honeycombFace (0,false) d) b=v d := by
    change markedCoords A (p.2,k) (p.1.val.val (honeycombFace (0,false) d))=_
    rw [p.1.property]
  ext i
  rw [branchSeries,PowerSeries.coeff_mk]
  let u := sectionMoment (x*y) i (Nat.mul_pos (NeZero.pos x) (NeZero.pos y)) v z hz (marked_phase A _)
  change _ = l p.1 u
  rw [←extendMoment_of_mem (l p.1) u]
  have h := congrArg (extendMoment (l p.1)) ((Pi.basisFun ℂ (Box (x*y))).sum_repr u.val)
  rw [←h]
  simp only [componentSection,Bool.false_eq_true,if_false,map_sum,map_mul,aeval_C,map_pow,aeval_X,root,
    Pi.basisFun_repr, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  let α := extendMoment (l p.1) ((Pi.basisFun ℂ (Box (x*y))) j)
  let q := v 0^j.1.val*v 1^j.2.1.val*v 2^j.2.2.val
  change PowerSeries.coeff i (PowerSeries.C α*q) = PowerSeries.coeff i q*α
  rw [PowerSeries.coeff_C_mul,mul_comm]

/-- Each Taylor compatibility condition on a normalized physical section
supplies one spin polynomial for *all* branches through that collision. -/
theorem componentSection_collision_jets (l : Normalized x y z)
    (hl : l∈LinearMap.ker (obstructionMap x y z hz A)) (M : Matching x y) (k : Fin 4) (N : ℕ) :
    ∃ f : ChartRing x y, ∀ b, (PowerSeries.X : Disc)^N ∣
      aeval (fun e => spinGerm A M k e b)
        (componentSection false (l (branchEquiv M b).val.1)-f) := by
  have h := congrFun (congrFun (LinearMap.mem_ker.mp hl) M) k
  change discrepancy _ (branchSeries hz A l M k)=0 at h
  have mem := LinearMap.mem_ker.mpr h
  rw [ker_discrepancy,range_restrict] at mem
  obtain ⟨g,hg,hjets⟩ := (actual_spin_completion A M k _).mp mem N
  change g∈Algebra.adjoin ℂ (Set.range (spinGerm A M k)) at hg
  rw [Algebra.adjoin_range_eq_range_aeval] at hg
  obtain ⟨f,rfl⟩ := hg
  refine ⟨f,fun b => ?_⟩
  rw [map_sub,componentSection_branch hz A]
  have ev (F : ChartRing x y) : aeval (fun e => spinGerm A M k e b) F =
      aeval (spinGerm A M k) F b := by
    induction F using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp,hq]
    | mul_X p e hp => simp [hp]
  rw [ev]
  exact hjets b

end Baxter.XYZ.Collision
