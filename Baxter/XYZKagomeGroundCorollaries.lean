/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeClassification
import Baxter.XYZKagomePhysicalAxes
import Baxter.XYZHexagonProjector

noncomputable section
open Matrix
open scoped ComplexOrder Topology
namespace Baxter.XYZ

/-- Theorem 1 in the original axes. For real, nonzero, pairwise distinct exchanges with
`J₀J₁ + J₁J₂ + J₂J₀ = 0` and positive sum, a permutation of the axes and a positive factor
`g` bring the exchanges to `g(1+z), g(1-z), g(z²-1)/2` with `0 < z < 1`, and on the kagome
torus with periods `x, y ≥ 2` the eigenspace of energy `E₀ = -(xy/2)(J₀+J₁+J₂)` is the span
of the colouring products, rotated to the original axes. -/
theorem kagome_physical_full_span (x y : ℕ) [NeZero x] [NeZero y] (hx : 2≤x) (hy : 2≤y)
    (J : Fin 3 → ℝ) (hn : ∀ i,J i≠0) (hd : Function.Injective J)
    (hl : J 0*J 1+J 1*J 2+J 2*J 0=0) (hs : 0<J 0+J 1+J 2) :
    let H := kagomeBondSum x y (J 0) (J 1) (J 2)
    let E : ℂ := -(x*y:ℂ)/2*((J 0:ℂ)+J 1+J 2)
    ∃ (π : Equiv.Perm (Fin 3)) (U : SpinAxisChange π) (g z : ℝ), 0<g ∧ 0<z ∧ z<1 ∧
      J (π 0)=g*(1+z) ∧ J (π 1)=g*(1-z) ∧ J (π 2)=g*((z^2-1)/2) ∧
      energySpace H E=(kagomePhaseSpan x y z).map (spinRotation U (Edge x y)).mulVecLin := by
  obtain ⟨_,_,π,U,g,z,hg,hz,h1,j0,j1,j2,space⟩ := kagome_physical_axes x y J hn hd hl hs
  exact ⟨π,U,g,z,hg,hz,h1,j0,j1,j2,(kagome_ground_eq_phase_span hx hy z hz h1) ▸ space⟩

namespace Hexagon

theorem projector_kills_ground {x y : ℕ} [NeZero x] [NeZero y] (hx : 2≤x) (hy : 2≤y)
    (f : Site ↪ Edge x y) (hf : PeriodicHexagon f) (z : ℝ) (hz : 0<z) (h1 : z<1)
    {v} (hv : v∈kagomeGround x y z) : liftCylinder f defectProjector *ᵥ v=0 :=
  projector_kills_span f hf z (kagome_ground_eq_phase_span hx hy z hz h1 ▸ hv)

theorem zero_ground_marginal {x y : ℕ} [NeZero x] [NeZero y] (hx : 2≤x) (hy : 2≤y)
    (f : Site ↪ Edge x y) (hf : PeriodicHexagon f) (z : ℝ) (hz : 0<z) (h1 : z<1)
    (D : Matrix (Word (Edge x y)) (Word (Edge x y)) ℂ) (hd : ∀ t,(fun s => D s t)∈kagomeGround x y z) :
    localExpectation (partialDensity f D) defectProjector=0 :=
  zero_defect_marginal f hf z D (fun t => kagome_ground_eq_phase_span hx hy z hz h1 ▸ hd t)

theorem zero_ground_limit (x y : ℕ → ℕ) [∀ n,NeZero (x n)] [∀ n,NeZero (y n)]
    (hx : ∀ n,2≤x n) (hy : ∀ n,2≤y n) (f : ∀ n,Site ↪ Edge (x n) (y n))
    (hf : ∀ n,PeriodicHexagon (f n)) (z : ℝ) (hz : 0<z) (h1 : z<1)
    (D : ∀ n,Matrix (Word (Edge (x n) (y n))) (Word (Edge (x n) (y n))) ℂ)
    (hd : ∀ n t,(fun s => D n s t)∈kagomeGround (x n) (y n) z)
    (ρ : Matrix (Word Site) (Word Site) ℂ)
    (hρ : ∀ s t,Filter.Tendsto (fun n => partialDensity (f n) (D n) s t) Filter.atTop (𝓝 (ρ s t))) :
    localExpectation ρ defectProjector=0 :=
  zero_defect_limit x y f hf z D (fun n t => kagome_ground_eq_phase_span (hx n) (hy n) z hz h1 ▸ hd n t) ρ hρ

end Hexagon
end Baxter.XYZ
