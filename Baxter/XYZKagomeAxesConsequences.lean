/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeGroundCorollaries
import Baxter.XYZEntropy

noncomputable section
open Matrix Filter
open scoped Topology
namespace Baxter.XYZ

/-- Ground eigenspace of the physical kagome Hamiltonian in the original axes. -/
def physicalKagomeGround (x y : ℕ) [NeZero x] [NeZero y] (J : Fin 3 → ℝ) :=
  energySpace (kagomeBondSum x y (J 0) (J 1) (J 2)) (-(x*y:ℂ)/2*((J 0:ℂ)+J 1+J 2))

theorem physical_kagome_dimension (x y : ℕ) [NeZero x] [NeZero y] (hx : 2≤x) (hy : 2≤y)
    (J : Fin 3 → ℝ) (hn : ∀ i,J i≠0) (hd : Function.Injective J)
    (hl : J 0*J 1+J 1*J 2+J 2*J 0=0) (hs : 0<J 0+J 1+J 2) :
    Module.finrank ℂ (physicalKagomeGround x y J)=matchingWeight x y := by
  obtain ⟨_,_,π,U,g,z,_,hz,h1,_,_,_,space⟩ := kagome_physical_axes x y J hn hd hl hs
  obtain ⟨hu,hu'⟩ := spinRotation_unitary (I:=Edge x y) U
  let T := Matrix.toLin'OfInv hu hu'
  unfold physicalKagomeGround
  rw [space]
  exact (LinearEquiv.finrank_map_eq T _).trans (kagome_ground_dimension hx hy z hz h1)

/-- The comparison with labelled colourings uses the eigenspace in
the original physical units, for both periods varying independently. -/
theorem physical_kagome_entropy_of_colouring (x y : ℕ → ℕ) [∀ n,NeZero (x n)] [∀ n,NeZero (y n)]
    (hx : ∀ n,2≤x n) (hy : ∀ n,2≤y n) (J : Fin 3 → ℝ) (hn : ∀ i,J i≠0)
    (hd : Function.Injective J) (hl : J 0*J 1+J 1*J 2+J 2*J 0=0) (hs : 0<J 0+J 1+J 2)
    (gx : Tendsto x atTop atTop) (gy : Tendsto y atTop atTop) (p : ℝ)
    (h : Tendsto (fun n => Real.log (Nat.card (Colouring (x n) (y n)))/(2*((x n*y n:ℕ):ℝ))) atTop (𝓝 p)) :
    Tendsto (fun n => Real.log (Module.finrank ℂ (physicalKagomeGround (x n) (y n) J))/
      (3*((x n*y n:ℕ):ℝ))) atTop (𝓝 ((2/3)*p)) := by
  have grow : Tendsto (fun n => x n*y n) atTop atTop := gx.atTop_mul_atTop₀ gy
  have hq := kagome_entropy_of_classification kagome_classification x y hx hy (1/2) (by norm_num)
    (by norm_num) grow p h
  convert hq using 1
  funext n
  rw [physical_kagome_dimension _ _ (hx n) (hy n) J hn hd hl hs,
    kagome_ground_dimension (hx n) (hy n) (1/2) (by norm_num) (by norm_num)]

namespace Hexagon

theorem projector_kills_physical_ground {x y : ℕ} [NeZero x] [NeZero y] (hx : 2≤x) (hy : 2≤y)
    (f : Site ↪ Edge x y) (hf : PeriodicHexagon f) (J : Fin 3 → ℝ) (hn : ∀ i,J i≠0)
    (hd : Function.Injective J) (hl : J 0*J 1+J 1*J 2+J 2*J 0=0) (hs : 0<J 0+J 1+J 2)
    {v} (hv : v∈physicalKagomeGround x y J) : liftCylinder f defectProjector *ᵥ v=0 := by
  obtain ⟨π,U,g,z,_,_,_,_,_,_,space⟩ := kagome_physical_full_span x y hx hy J hn hd hl hs
  rw [physicalKagomeGround,space] at hv
  obtain ⟨w,hw,rfl⟩ := hv
  let R := spinRotation U (Edge x y)
  change liftCylinder f defectProjector *ᵥ (R *ᵥ w)=0
  induction hw using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨c,a,hc,_,rfl⟩ := hv
    rw [show R=spinRotation U (Edge x y) from rfl,rotated_coherent]
    exact projector_kills_colouring f hf ⟨c,hc⟩ (fun i => U.matrix *ᵥ a i)
  | zero => simp
  | add a b _ _ ha hb => rw [mulVec_add,mulVec_add,ha,hb,zero_add]
  | smul t v _ h => rw [mulVec_smul,mulVec_smul,h,smul_zero]

theorem zero_physical_ground_marginal {x y : ℕ} [NeZero x] [NeZero y] (hx : 2≤x) (hy : 2≤y)
    (f : Site ↪ Edge x y) (hf : PeriodicHexagon f) (J : Fin 3 → ℝ) (hn : ∀ i,J i≠0)
    (hd : Function.Injective J) (hl : J 0*J 1+J 1*J 2+J 2*J 0=0) (hs : 0<J 0+J 1+J 2)
    (D : Matrix (Word (Edge x y)) (Word (Edge x y)) ℂ)
    (hD : ∀ t,(fun s => D s t)∈physicalKagomeGround x y J) :
    localExpectation (partialDensity f D) defectProjector=0 := by
  rw [partialDensity_dual,expectation_apply,Matrix.trace_mul_comm]
  have H : liftCylinder f defectProjector *D=0 := by
    ext s t
    exact congrFun (projector_kills_physical_ground hx hy f hf J hn hd hl hs (hD t)) s
  rw [H,Matrix.trace_zero]

theorem zero_physical_ground_limit (x y : ℕ → ℕ) [∀ n,NeZero (x n)] [∀ n,NeZero (y n)]
    (hx : ∀ n,2≤x n) (hy : ∀ n,2≤y n) (f : ∀ n,Site ↪ Edge (x n) (y n))
    (hf : ∀ n,PeriodicHexagon (f n)) (J : Fin 3 → ℝ) (hn : ∀ i,J i≠0)
    (hd : Function.Injective J) (hl : J 0*J 1+J 1*J 2+J 2*J 0=0) (hs : 0<J 0+J 1+J 2)
    (D : ∀ n,Matrix (Word (Edge (x n) (y n))) (Word (Edge (x n) (y n))) ℂ)
    (hD : ∀ n t,(fun s => D n s t)∈physicalKagomeGround (x n) (y n) J)
    (ρ : Matrix (Word Site) (Word Site) ℂ)
    (hρ : ∀ s t,Tendsto (fun n => partialDensity (f n) (D n) s t) atTop (𝓝 (ρ s t))) :
    localExpectation ρ defectProjector=0 := by
  let e := fun n => localExpectation (partialDensity (f n) (D n)) defectProjector
  have he : Tendsto e atTop (𝓝 (localExpectation ρ defectProjector)) := by
    simp only [e,expectation_apply,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
    exact tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun t _ => (hρ s t).mul_const _
  exact tendsto_nhds_unique_of_eventuallyEq he tendsto_const_nhds
    (Eventually.of_forall fun n => zero_physical_ground_marginal (hx n) (hy n) (f n) (hf n) J hn hd hl hs (D n) (hD n))

end Hexagon
end Baxter.XYZ

