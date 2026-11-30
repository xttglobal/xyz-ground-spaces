/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZLocalPhaseDensity

noncomputable section
open Matrix
open scoped ComplexOrder
namespace Baxter.XYZ

theorem plane_colour_triColour (u : Plane) : planeColour u=triColour (dvd_zero 3) (dvd_zero 3) u := by
  have cast0 (a : ZMod 0) : ZMod.castHom (dvd_zero 3) (ZMod 3) a=
      Int.castRingHom (ZMod 3) (planeInteger a) := by
    have he : ((planeInteger a : ℤ) : ZMod 0)=a := Int.cast_id
    exact (congrArg (ZMod.castHom (dvd_zero 3) (ZMod 3)) he.symm).trans
      (map_intCast (ZMod.castHom (dvd_zero 3) (ZMod 3)) (planeInteger a))
  simp only [triColour,planeColour,map_sub,cast0]

/-- The simultaneous local symmetry and elementary triangle constraints form a
closed linear subspace on each finite patch. -/
def planeLocalSpace {k : ℕ} (R : Finset Plane) (z : ℝ) : Submodule ℂ (Word (R × Fin k) → ℂ) :=
  symmetricSpace R k ⊓ ⨅ f : {f : Face (R × Fin k) // ∃ q : Plane × Bool, ∃ π : Equiv.Perm (Fin 3),
    ∀ i,(f i).1.val=triSites q (π i)}, LinearMap.ker (liftFace f.val (h z-e z • 1)).mulVecLin

theorem mem_planeLocalSpace {k : ℕ} (R : Finset Plane) (z : ℝ) (v : Word (R × Fin k) → ℂ) :
    v∈planeLocalSpace R z ↔ PlaneLocal R z v := by
  change (_ ∧ _ ) ↔ (_ ∧ _)
  apply and_congr_right
  intro _
  exact ⟨fun h f hf => ((Submodule.mem_iInf _).mp h) ⟨f,hf⟩,
    fun h => (Submodule.mem_iInf _).mpr fun f => h f.val f.property⟩

theorem planeLocal_product {k : ℕ} (R : Finset Plane) (z : ℝ) (v : Fin 3 → Spinor)
    (hp : Phase z (v 0) (v 1) (v 2)) :
    productVector (fun j : R × Fin k => v (planeColour j.1.val))∈planeLocalSpace R z := by
  apply (mem_planeLocalSpace _ _ _).mpr
  refine ⟨coherent_symmetric k (fun u : R => v (planeColour u.val)),?_⟩
  rintro f ⟨q,π,H⟩
  let c (i : Fin 3) := planeColour (f i).1.val
  have he : c = (fun i => triColour (dvd_zero 3) (dvd_zero 3) (triSites q (π i))) :=
    funext fun i => (plane_colour_triColour _).trans (congrArg (triColour (dvd_zero 3) (dvd_zero 3)) (H i))
  have hc : Function.Injective c := he ▸ ((triangular_colours (dvd_zero 3) (dvd_zero 3) q).comp π.injective)
  exact lift_product z f (fun j : R × Fin k => v (planeColour j.1.val)) (phase_permute z v hp c hc)

theorem phase_positive {z : ℝ} {D : Fin 3 → QubitOp} (hD : IsPhaseDensity z D) (i) :
    (D i).PosSemidef := by
  obtain ⟨v,hv,_⟩ := hD
  rw [(hv i).2]
  exact posSemidef_vecMulVec_self_star _

theorem phase_trace {z : ℝ} {D : Fin 3 → QubitOp} (hD : IsPhaseDensity z D) (i) :
    (D i).trace=1 := by
  obtain ⟨v,hv,_⟩ := hD
  rw [(hv i).2,trace_vecMulVec,dotProduct_comm]
  exact (hv i).1

def coherentPlaneState (k : ℕ) (z : ℝ) (D : Fin 3 → QubitOp) (hD : IsPhaseDensity z D) :
    InfiniteSpinState (Plane × Fin k) :=
  infiniteProductState (fun v => D (planeColour v.1)) (fun _ => phase_positive hD _)
    (fun _ => phase_trace hD _)

/-- Every ordered phase defines a normalized frustration-free state,
at every spin k/2 and without choosing an affine chart for a spinor. -/
theorem coherentPlane_frustrationFree (k : ℕ) (z : ℝ) (D : Fin 3 → QubitOp) (hD : IsPhaseDensity z D) :
    InfiniteFrustrationFree (coherentPlaneState k z D hD) z := by
  obtain ⟨v,hv,hp⟩ := hD
  intro R t
  let a (j : R × Fin k) := v (planeColour j.1.val)
  let w := productVector a
  have hρ : siteTensor (fun j : R × Fin k => D (planeColour j.1.val))=vecMulVec w (star w) := by
    rw [show (fun j : R × Fin k => D (planeColour j.1.val)) =
        (fun j => vecMulVec (a j) (star (a j))) from funext (fun j => (hv _).2),tensor_projection]
  have hcol : (fun s => siteTensor (fun j : R × Fin k => D (planeColour j.1.val)) s t) =
      star (w t) • w := by rw [hρ]; funext s; exact mul_comm _ _
  change PlaneLocal R z (fun s => siteTensor (fun j : R × Fin k => D (planeColour j.1.val)) s t)
  rw [hcol]
  exact (mem_planeLocalSpace _ _ _).mp ((planeLocalSpace R z).smul_mem _ (planeLocal_product R z v hp))

end Baxter.XYZ
