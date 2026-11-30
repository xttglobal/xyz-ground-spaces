/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCollisionFunctor
import Baxter.XYZKagomeEdgeGluing

/-! Simultaneous infinitesimal physical kagome deformations at a matching
collision, including every shared edge. -/
noncomputable section
namespace Baxter.XYZ.Collision

variable {x y : ℕ} [NeZero x] [NeZero y] {M : Matching x y}
variable {R : Type*} [CommRing R] [Algebra ℂ R]

omit [NeZero x] [NeZero y] [Algebra ℂ R] in
theorem parameterConditions (t : Vertices x y → R) :
    parameterEdgeIdeal M t = ⊥ ↔
      ∀ e : Edge x y, (e∉M.val → t (e.1,false)=t (whiteEnd e,true)) ∧
        (e∈M.val → t (e.1,false)^2=t (whiteEnd e,true)^2) := by
  rw [parameterEdgeIdeal,eq_bot_iff,Ideal.span_le]
  constructor
  · intro h e
    have he := h (Set.mem_range_self e)
    by_cases hm : e∈M.val <;> simpa [hm,sub_eq_zero] using he
  · rintro h _ ⟨e,rfl⟩
    by_cases hm : e∈M.val
    · simpa [hm,sub_eq_zero] using (h e).2 hm
    · simpa [hm,sub_eq_zero] using (h e).1 hm

def GluedGerms (c : Honeycomb.Fibre M) (φ : R →ₐ[ℂ] ℂ) (z A B : ℂ) :=
  {F : Vertices x y → PhaseGerm φ z A B // spinEdgeIdeal c.val (fun v => (F v).val) = ⊥}

def PointedCycles (M : Matching x y) (φ : R →ₐ[ℂ] ℂ) :=
  {t : CycleParameters M R // ∀ j,φ (t.val j)=0}

private def gapScale (φ : R →ₐ[ℂ] ℂ) : LinearMap.ker φ.toLinearMap ≃ LinearMap.ker φ.toLinearMap where
  toFun x := (2:ℂ) • x
  invFun x := (1/2:ℂ) • x
  left_inv x := by change (1/2:ℂ) • ((2:ℂ) • x)=x; rw [smul_smul]; norm_num
  right_inv x := by change (2:ℂ) • ((1/2:ℂ) • x)=x; rw [smul_smul]; norm_num

def collisionGermsEquiv (c : Honeycomb.Fibre M) (φ : R →ₐ[ℂ] ℂ)
    (units : ∀ t : R,φ t≠0 → IsUnit t) (nil : ∀ t : R,φ t=0 → IsNilpotent t)
    (z : ℝ) (hz : 0<z) (h1 : z<1) {A : ℂ} (p : Arc z A) :
    GluedGerms c φ z A (PowerSeries.constantCoeff p.singleton) ≃ PointedCycles M φ := by
  let G := (phaseGermEquiv φ units nil z hz h1 p).trans (gapScale φ)
  have gap_eq (f : PhaseGerm φ z A (PowerSeries.constantCoeff p.singleton)) : (G f).val = f.val.gap := by
    change (2:ℂ) • (algebraMap ℂ R (1/2)*f.val.gap) = _
    rw [Algebra.smul_def,←mul_assoc,←map_mul]
    norm_num
  have hsq : z^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+z by linarith)]
  have hp1 : ((z:ℂ)^2) ≠ 1 := by exact_mod_cast hsq.ne
  have hp9 : ((z:ℂ)^2) ≠ 9 := by exact_mod_cast (show z^2≠9 by linarith)
  have equations (F : Vertices x y → PhaseGerm φ z A (PowerSeries.constantCoeff p.singleton)) :
      spinEdgeIdeal c.val (fun v => (F v).val) = parameterEdgeIdeal M (fun v => (G (F v)).val) := by
    simp only [gap_eq]
    exact physical_edge_ideal_at_collision φ.toRingHom units (by simpa using (show (z:ℂ)≠0 by exact_mod_cast hz.ne'))
      (by simpa using hp1) (by simpa using hp9) c _ (fun v => (F v).property.1)
      (fun v => (F v).property.2.1) (fun v => (F v).property.2.2) p.distinct
  let toNode (F : GluedGerms c φ z A (PowerSeries.constantCoeff p.singleton)) : NodeParameters M R :=
    ⟨fun v => (G (F.val v)).val,
      (parameterConditions _).mp ((equations F.val).symm.trans F.property)⟩
  refine { toFun := fun F => ⟨collisionParameters M R (toNode F),?_⟩
           invFun := fun t => ⟨fun v => G.symm ⟨t.val.val ((complementGraph M).connectedComponentMk v),t.property _⟩,?_⟩
           left_inv := ?_
           right_inv := ?_ }
  · intro j
    induction j using Quot.ind with | _ v => exact (G (F.val v)).property
  · rw [equations]
    apply (parameterConditions _).mpr
    simp only [Equiv.apply_symm_apply]
    exact ((collisionParameters M R).symm t.val).property
  · intro F
    apply Subtype.ext
    funext v
    apply G.injective
    rw [Equiv.apply_symm_apply]
    rfl
  · intro t
    apply Subtype.ext
    apply (collisionParameters M R).symm.injective
    rw [Equiv.symm_apply_apply]
    apply Subtype.ext
    funext v
    exact congrArg Subtype.val (G.apply_symm_apply _)

end Baxter.XYZ.Collision
