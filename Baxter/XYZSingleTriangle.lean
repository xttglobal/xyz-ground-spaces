/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZTriangularFinite
import Baxter.XYZSpinBonds

noncomputable section
open Matrix
open scoped ComplexOrder
namespace Baxter.XYZ

def singleFaces (k : ℕ) (p : Fin 3 → Fin k) : Face (Fin 3 × Fin k) :=
  constituentFace (Function.Embedding.refl _) p

def singleTriangleH (k : ℕ) (z : ℝ) := ((k:ℂ)⁻¹) • faceSum z (singleFaces k)

def singleTriangleGround (k : ℕ) (z : ℝ) :=
  symmetricSpace (Fin 3) k ⊓ energySpace (singleTriangleH k z) ((k:ℂ)^2*e z)

def singleTriangleSpan (k : ℕ) (z : ℝ) : Submodule ℂ (Word (Fin 3 × Fin k) → ℂ) :=
  Submodule.span ℂ {v | ∃ a : Fin 3 → Spinor, Phase z (a 0) (a 1) (a 2) ∧
    v=productVector (a ∘ Prod.fst)}

private theorem single_scale (k : ℕ) (hk : 0<k) (z : ℝ) :
    (k:ℂ)^2*e z = (k:ℂ)⁻¹*((Fintype.card (Fin 3 → Fin k):ℂ)*e z) := by
  have h : (k:ℂ)≠0 := by exact_mod_cast hk.ne'
  simp [Fintype.card_pi]
  field_simp

theorem singleTriangle_bonds (k : ℕ) (hk : 0<k) (z : ℝ) :
    let B := spinBond (A:=Fin 3) (1+z) (1-z) (((z:ℂ)^2-1)/2) k
    singleTriangleH k z=B 0 1+B 1 2+B 2 0 := by
  have h := constituent_face_bonds k (Function.Embedding.refl (Fin 3)) (1+z) (1-z) (((z:ℂ)^2-1)/2)
  have h' : (k:ℂ)≠0 := by exact_mod_cast hk.ne'
  dsimp only
  unfold singleTriangleH faceSum singleFaces Baxter.XYZ.h
  rw [h,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ h',one_smul]
  rfl

theorem singleTriangle_positive (k : ℕ) (hk : 0<k) (z : ℝ) :
    (singleTriangleH k z-((k:ℂ)^2*e z) • 1).PosSemidef := by
  rw [singleTriangleH,single_scale k hk,← smul_smul,← smul_sub]
  exact (volume_posSemidef _ _).smul (show (0:ℂ)≤(k:ℂ)⁻¹ by positivity)

/-- The complete physical k/2 triangle ground space has dimension 6k and
is spanned by its three-spin coherent products at a common phase. -/
theorem singleTriangle_classification (k : ℕ) (hk : 0<k) (z : ℝ) (hz : 0<z) :
    singleTriangleGround k z=singleTriangleSpan k z ∧
      Module.finrank ℂ (singleTriangleGround k z)=6*k := by
  let c : Fin 3 × Fin k → Fin 3 := Prod.fst
  have hc (a) : (colourSites c a).card=k := by
    have H : colourSites c a = ({a}:Finset _) ×ˢ (Finset.univ:Finset (Fin k)) := by
      ext ⟨i,j⟩
      simp [colourSites,c,eq_comm]
    simp [H]
  let M := (affineSpan (z:ℂ) k).map (pullCounts c k hc)
  have phase : singleTriangleSpan k z ≤ singleTriangleGround k z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    refine ⟨coherent_symmetric k a,(mem_energySpace _ _ _).mpr ?_⟩
    rw [singleTriangleH,smul_mulVec,single_scale k hk,← smul_smul]
    apply congrArg
    exact product_at_volume_energy z (singleFaces k) (a ∘ Prod.fst) (fun _ => ha)
  have lower : M ≤ singleTriangleSpan k z := by
    dsimp only [M]
    rw [affineSpan,Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨x,y,t,h,rfl⟩,rfl⟩
    apply Submodule.subset_span
    refine ⟨![slope x,slope y,slope t],(affine_phase_iff _ _ _ _).mpr h,?_⟩
    rw [affine_pull_product]
    congr 1
    funext ⟨i,j⟩
    fin_cases i <;> rfl
  obtain ⟨hs,hd⟩ := symmetric_cube_classification z hz k hk
  have top : singleTriangleGround k z ≤ M := by
    intro v hv
    have he := (mem_energySpace _ _ _).mp hv.2
    rw [singleTriangleH,smul_mulVec,single_scale k hk,← smul_smul] at he
    have h : (k:ℂ)≠0 := by exact_mod_cast hk.ne'
    have K := (volume_energy_iff _ _ v).mp ((smul_right_injective _ (inv_ne_zero h)) he)
    change v∈(affineSpan (z:ℂ) k).map _
    rw [← hs]
    exact symmetric_reduction z c k hc (singleFaces k (fun _ => ⟨0,hk⟩)) (fun _ => rfl)
      v (fun ⟨i,a⟩ ⟨j,b⟩ hij => by
        change i=j at hij
        subst j
        exact onsite_swap hv.1 i a b) (K _)
  refine ⟨le_antisymm (top.trans lower) phase,?_⟩
  rw [le_antisymm top (lower.trans phase),← ((affineSpan (z:ℂ) k).equivMapOfInjective
    (pullCounts c k hc) (pullCounts_injective _ _ _)).finrank_eq,← hs,hd]

end Baxter.XYZ
