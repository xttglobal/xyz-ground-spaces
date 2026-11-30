/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZLocalPhaseDensity

noncomputable section
open Matrix
open scoped ComplexOrder
namespace Baxter.XYZ

private theorem expectation_rank_one {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → ℂ) (M : Matrix V V ℂ) :
    localExpectation (vecMulVec w (star w)) M=star w ⬝ᵥ (M *ᵥ w) := by
  rw [expectation_apply,Matrix.trace_mul_comm,Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm]

theorem pure_face (z : ℝ) (D : Fin 3 → QubitOp) (hD : ∀ i, D i*D i=D i ∧ (D i).PosSemidef)
    (ht : ∀ i,(D i).trace=1) (he : localExpectation (siteTensor D) (faceWordExcess z)=0) :
    IsPhaseDensity z D := by
  choose v hv hmat using fun i => pure_qubit_spinor (D i) (hD i).2 (ht i) (hD i).1
  refine ⟨v,fun i => ⟨hv i,hmat i⟩,?_⟩
  rw [funext hmat,tensor_projection,expectation_rank_one] at he
  have K := ((physical_posSemidef z).submatrix wordTriple).dotProduct_mulVec_zero_iff (productVector v)
  have h0 := K.mp he
  have pro : productVector v ∘ wordTriple.symm=tensor3 (v 0) (v 1) (v 2) := by
    funext t
    simp [productVector,Fin.prod_univ_three,wordTriple,tensor3,mul_assoc]
  change (h z-e z • 1).submatrix wordTriple wordTriple *ᵥ productVector v=0 at h0
  rw [submatrix_mulVec_equiv,pro] at h0
  have hz0 : (h z-e z • 1) *ᵥ tensor3 (v 0) (v 1) (v 2)=0 := by
    funext t
    simpa only [Function.comp_apply,Equiv.apply_symm_apply,Pi.zero_apply] using congrFun h0 (wordTriple.symm t)
  rw [physical_gram,smul_mulVec,smul_eq_zero,conjTranspose_mul_self_mulVec_eq_zero] at hz0
  exact (product_rows _ _ _ _).mp (by simpa using hz0)

def originSpins {k : ℕ} (hk : 0<k) : Fin 3 ↪ (Plane × Fin k) :=
  constituentFace (triangularFace (x:=0) (y:=0) (dvd_zero _) (dvd_zero _) (0,false)) (fun _ => ⟨0,hk⟩)

theorem origin_colour {k : ℕ} (hk : 0<k) (i) : planeColour ((originSpins hk) i).1=i := by
  exact (by decide : ∀ j : Fin 3, planeColour (triSites ((0:Plane),false) j)=j) i

theorem plane_face_expectation {k : ℕ} (hk : 0<k) (z : ℝ)
    (ω : InfiniteSpinState (Plane × Fin k)) (hω : InfiniteFrustrationFree ω z) :
    localExpectation (ω.density (originSpins hk)) (faceWordExcess z)=0 := by
  classical
  let f := originSpins hk
  let R := Finset.univ.image (fun i => (f i).1)
  have hi (i) : (f i).1∈R := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let g : Face (R × Fin k) := ⟨fun i => (⟨_,hi i⟩,(f i).2),
    fun _ _ he => f.injective (congrArg (patchSites R k) he)⟩
  let D := ω.density (patchSites R k)
  have marginal : ω.density f=partialDensity g D := ω.consistent (patchSites R k) g
  have eq := lift_face_excess g z
  have kill : liftFace g (h z-e z • 1)*D=0 := by
    ext s t
    exact congrFun ((hω R t).2 g ⟨(0,false),Equiv.refl _,fun _ => rfl⟩) s
  change localExpectation (ω.density f) _=0
  rw [marginal,partialDensity_dual,eq,expectation_apply,Matrix.trace_mul_comm,kill,Matrix.trace_zero]

end Baxter.XYZ
