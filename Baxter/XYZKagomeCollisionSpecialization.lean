/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCollisionDeformations
import Baxter.XYZKagomeNormalizationSpecialization

/-! Evaluation of a collision arc through an arbitrary cycle coordinate
with the same squared value as the base coordinate. -/
noncomputable section
open PowerSeries
namespace Baxter.XYZ.Collision

variable {R : Type*} [CommRing R]

/-- The centre and singleton need only be evaluated on the base disc.
The signed half-gap may be any other solution of the common quadric. -/
def cycleFace {z A : ℂ} (p : Arc z A) (ρ : Disc →+* R) (u : R) (hu : u^2=(ρ X)^2) :
    AffineFace (ρ (C z)) where
  b := ρ p.singleton
  u := ρ p.center+u
  v := ρ p.center-u
  F := by
    have h := congrArg ρ p.first
    simp only [map_add,map_mul,map_sub,map_zero] at h
    linear_combination h-hu
  G := by
    have h := congrArg ρ p.second
    simp only [map_add,map_mul,map_sub,map_zero] at h
    linear_combination h-(ρ (C z))*(ρ p.singleton)*hu

def formalCycle {n : ℕ} (i : Option (Fin n)) : localRing n :=
  match i with
  | none => algebraMap Disc _ X
  | some j => ⟨coordinate j,Algebra.subset_adjoin ⟨j,rfl⟩⟩

theorem formalCycle_square {n : ℕ} (i : Option (Fin n)) :
    (formalCycle i)^2 = (algebraMap Disc (localRing n) X)^2 := by
  cases i with
  | none => rfl
  | some j =>
    apply Subtype.ext
    change coordinate j ^ 2 = _
    rw [pow_two,coordinate_square]
    funext b
    change (PowerSeries.X:Disc)^2*1=PowerSeries.X^2
    rw [mul_one]

def formalCycleFace {z A : ℂ} (p : Arc z A) {n : ℕ} (i : Option (Fin n)) :
    AffineFace (algebraMap Disc (localRing n) (C z)) :=
  cycleFace p (algebraMap Disc (localRing n)) (formalCycle i) (formalCycle_square i)

variable [Algebra ℂ R]

theorem formalCycle_specializes {n : ℕ} (t : R) (ht : IsNilpotent t) (y : Fin n → R)
    (h : ∀ i,y i^2=t^2) (i : Option (Fin n)) :
    cycleSpecialization t ht y h (formalCycle i) = i.elim t y := by
  cases i with
  | none =>
    change cycleSpecialization t ht y h (algebraMap Disc _ X)=t
    rw [cycleSpecialization_scalar,nilpotentDiscMap_X]
  | some j => exact cycleSpecialization_coordinate t ht y h j

/-- Each shared-face test-ring deformation is recovered by the same
specialization of the reduced sign ring on all its cycle coordinates. -/
theorem formalFace_specializes {n : ℕ} (φ : R →ₐ[ℂ] ℂ)
    (units : ∀ r : R,φ r≠0 → IsUnit r) (z : ℝ) (hz : 0<z) (h1 : z<1)
    {A : ℂ} (p : Arc z A) (t : R) (ht : IsNilpotent t) (hφ : φ t=0)
    (y : Fin n → R) (h : ∀ i,y i^2=t^2) (hy : ∀ i,φ (y i)=0) (i : Option (Fin n))
    (f : PhaseGerm φ z A (constantCoeff p.singleton)) (gap : f.val.gap=2*i.elim t y) :
    let G := formalCycleFace p i
    let q := cycleSpecialization t ht y h
    q G.b=f.val.b ∧ q G.u=f.val.u ∧ q G.v=f.val.v := by
  let T := i.elim t y
  have hT : φ T=0 := by cases i with | none => exact hφ | some j => exact hy j
  let q := cycleSpecialization t ht y h
  let F := formalCycleFace p i
  have hb : q F.b = discEval ht p.singleton := cycleSpecialization_scalar _ _ _ _ _
  have hu : q F.u = discEval ht p.center + T := by
    change q (algebraMap Disc _ p.center+formalCycle i) = _
    rw [map_add,cycleSpecialization_scalar,formalCycle_specializes]; rfl
  have hv : q F.v = discEval ht p.center - T := by
    change q (algebraMap Disc _ p.center-formalCycle i) = _
    rw [map_sub,cycleSpecialization_scalar,formalCycle_specializes]; rfl
  let g := F.map q
  have gz : q (algebraMap Disc _ (C (z:ℂ))) = algebraMap ℂ R (z:ℂ) := by
    rw [cycleSpecialization_scalar,nilpotentDiscMap_C]
  let G : AffineFace (algebraMap ℂ R (z:ℂ)) := ⟨g.b,g.u,g.v,
    by simpa only [←gz] using g.F,by simpa only [←gz] using g.G⟩
  have hB : φ G.b = constantCoeff p.singleton := by
    change φ (q F.b)=_; rw [hb,discEval_residue _ φ hφ]
  have hU : φ G.u=A := by
    change φ (q F.u)=_; rw [hu,map_add,discEval_residue _ φ hφ,p.center_at_zero,hT,add_zero]
  have hV : φ G.v=A := by
    change φ (q F.v)=_; rw [hv,map_sub,discEval_residue _ φ hφ,p.center_at_zero,hT,sub_zero]
  have he : G.gap=f.val.gap := by change q F.u-q F.v=_; rw [hu,hv,gap]; dsimp [T]; ring
  have hsq : z^2<1 := by nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+z by linarith)]
  have H := physical_collision_coordinates φ.toRingHom units (z:=algebraMap ℂ R (z:ℂ))
    (by simpa using (show (z:ℂ)≠0 by exact_mod_cast hz.ne'))
    (by simpa using (show (z:ℂ)^2≠1 by exact_mod_cast hsq.ne))
    (by simpa using (show (z:ℂ)^2≠9 by exact_mod_cast (show z^2≠9 by linarith)))
    G f.val hB f.property.1 hU hV f.property.2.1 f.property.2.2 p.distinct
  have Uh := H.2.mpr he
  refine ⟨H.1.mpr (congrArg (·^2) he),Uh,?_⟩
  change G.v=f.val.v
  unfold AffineFace.gap at he
  linear_combination Uh-he

end Baxter.XYZ.Collision
