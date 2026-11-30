/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCollisionSpecialization
import Baxter.XYZKagomeRegularRestrictionKernel
import Baxter.XYZKagomeNormalizationBranches

/-! Finite-jet detection of the physical chart ideal at all matching
collisions uses the reduced cycle ring and the spin variables. -/
noncomputable section
open MvPolynomial PowerSeries Baxter.XYZ.Honeycomb
namespace Baxter.XYZ.Collision

variable {x y : ℕ} [NeZero x] [NeZero y] {M : Matching x y}
variable {R : Type*} [CommRing R] [Algebra ℂ R]

theorem collision_chart_radical_vanish (φ : R →ₐ[ℂ] ℂ) (units : ∀ r : R,φ r≠0 → IsUnit r)
    (nil : ∀ r : R,φ r=0 → IsNilpotent r) (z : ℝ) (hz : 0<z) (h1 : z<1)
    (c : Fibre M) {A : ℂ} (p : Arc z A) (t : Edge x y → R)
    (ht : VertexCondition (algebraMap ℂ R (z:ℂ)) t)
    (residue : ∀ e,φ (t e) = if c.val.val e=0 then constantCoeff p.singleton else A)
    (s : Bool) (P : ChartRing x y) (hP : P∈(chartFaceIdeal (z:ℂ) (fun _ => s)).radical) :
    aeval t P=0 := by
  classical
  let a : Fin 3 → ℂ := fun j => if j=0 then constantCoeff p.singleton else A
  let F := orderedFace c.val t ht
  have hr := orderedFace_residue φ.toRingHom c.val t ht a residue
  let germs (v : Vertices x y) : PhaseGerm φ z A (constantCoeff p.singleton) :=
    ⟨F v,hr v 0,hr v 1,hr v 2⟩
  let gd : GluedGerms c φ z A (constantCoeff p.singleton) := ⟨germs,orderedFace_glued c.val t ht⟩
  have hsqz : z^2<1 := by nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+z by linarith)]
  have phys := physical_edge_ideal_at_collision φ.toRingHom units (z:=algebraMap ℂ R (z:ℂ))
    (by simpa using (show (z:ℂ)≠0 by exact_mod_cast hz.ne'))
    (by simpa using (show (z:ℂ)^2≠1 by exact_mod_cast hsqz.ne))
    (by simpa using (show (z:ℂ)^2≠9 by exact_mod_cast (show z^2≠9 by linarith)))
    c F (fun v => (germs v).property.1) (fun v => (germs v).property.2.1)
    (fun v => (germs v).property.2.2) p.distinct
  let N : NodeParameters M R :=
    ⟨fun v => (F v).gap,(parameterConditions _).mp (phys.symm.trans gd.property)⟩
  let Cg := collisionParameters M R N
  let half := algebraMap ℂ R (1/2)
  have hhalf : (2:R)*half=1 := by
    simpa only [half,map_mul,map_ofNat,map_one] using
      congrArg (algebraMap ℂ R) (show (2:ℂ)*(1/2)=1 by norm_num)
  let q (j : Cycle M) := half * Cg.val j
  let component := (complementGraph M).connectedComponentMk
  have gap (v : Vertices x y) : (F v).gap=2*q (component v) := by
    change (F v).gap=2*(half*(F v).gap)
    rw [←mul_assoc,hhalf,one_mul]
  have qzero (j : Cycle M) : φ (q j)=0 := by
    induction j using Quot.ind with
    | _ v =>
      change φ (half*((F v).u-(F v).v))=0
      rw [map_mul,map_sub,show φ (F v).u=A from (germs v).property.2.1,
        show φ (F v).v=A from (germs v).property.2.2,sub_self,mul_zero]
  let anchorVal := q (anchor M)
  let rest (i : Fin (cycleCount M-1)) := q ((cycleIndex M).symm i).val
  have squares (i) : (rest i)^2=anchorVal^2 := by
    simp only [rest,anchorVal,q,mul_pow,Cg.property _ (anchor M)]
  let idx (j : Cycle M) : Option (Fin (cycleCount M-1)) :=
    if hj : j=anchor M then none else some (cycleIndex M ⟨j,hj⟩)
  have read (j : Cycle M) : (idx j).elim anchorVal rest=q j := by
    by_cases hj : j=anchor M <;> simp [idx,hj,anchorVal,rest]
  let F' (v : Vertices x y) := formalCycleFace p (idx (component v))
  have glue (e : Edge x y) : (F' (e.1,false)).atColour (c.val.val e) =
      (F' (whiteEnd e,true)).atColour (c.val.val e) := by
    by_cases hm : e∈M.val
    · rw [(zero_iff c e).mpr hm]
      rfl
    · have hadj : (complementGraph M).Adj (e.1,false) (whiteEnd e,true) := ⟨e,hm,Or.inl ⟨rfl,rfl⟩⟩
      have he := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
      exact congrArg (fun j => (formalCycleFace p (idx j)).atColour (c.val.val e)) he
  let U (e : Edge x y) := (F' (e.1,false)).atColour (c.val.val e)
  let hnil := nil anchorVal (qzero _)
  let ψ := cycleSpecialization anchorVal hnil rest squares
  letI : Algebra ℂ (localRing (cycleCount M-1)) := ((algebraMap Disc (localRing (cycleCount M-1))).comp (PowerSeries.C (R:=ℂ))).toAlgebra
  let ψa : localRing (cycleCount M-1) →ₐ[ℂ] R :=
    { toRingHom := ψ, commutes' := fun c =>
        (cycleSpecialization_scalar anchorVal hnil rest squares (PowerSeries.C c)).trans (nilpotentDiscMap_C _ _ _) }
  letI : IsReduced (localRing (cycleCount M-1)) := isReduced_of_injective
    (localRing (cycleCount M-1)).val Subtype.val_injective
  apply chart_radical_vanish_of_reduced_lift (z:ℂ) s t U (glued_vertex_condition c.val F' glue) ψa _ P hP
  intro e
  let v : Vertices x y := (e.1,false)
  have H := formalFace_specializes φ units z hz h1 p anchorVal hnil (qzero _) rest squares
    (fun i => qzero _) (idx (component v)) (germs v) (by rw [read]; exact gap v)
  have eval (i : Fin 3) : ψ ((F' v).atColour i)=(F v).atColour i := by
    fin_cases i
    · exact H.1
    · exact H.2.1
    · exact H.2.2
  exact (eval _).trans (orderedFace_at c.val t ht v e.2)

end Baxter.XYZ.Collision
