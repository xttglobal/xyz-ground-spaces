/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZPlanePhysicalCouplings
import Baxter.XYZPlaneExtremes

noncomputable section
open Matrix MeasureTheory
open scoped ENNReal
namespace Baxter.XYZ

private theorem undo_rotation {A : Type} (V : QubitOp) (vl : Vᴴ*V=1) (vr : V*Vᴴ=1)
    (ω : InfiniteSpinState A) :
    rotatedPlaneState Vᴴ (by rw [conjTranspose_conjTranspose,vr]) (rotatedPlaneState V vl ω)=ω := by
  apply InfiniteSpinState.eq_of_fin
  intro n f
  let R := siteTensor (fun _ : Fin n => V)
  have u : Rᴴ*R=1 := by simp only [R,tensor_conjTranspose,tensor_mul,vl,siteTensor_one]
  simp only [rotatedPlaneState_density,←tensor_conjTranspose,conjTranspose_conjTranspose]
  change Rᴴ*(R*ω.density f*Rᴴ)*R=ω.density f
  calc _ = (Rᴴ*R)*ω.density f*(Rᴴ*R) := by simp only [Matrix.mul_assoc]
       _ = _ := by rw [u,one_mul,mul_one]

theorem redo_rotation {A : Type} {π : Equiv.Perm (Fin 3)} (U : SpinAxisChange π)
    (ω : InfiniteSpinState A) :
    rotatedPlaneState U.matrix U.left_unitary
      (rotatedPlaneState U.matrixᴴ (by rw [conjTranspose_conjTranspose,U.right_unitary]) ω)=ω := by
  have h := undo_rotation U.matrixᴴ (by rw [conjTranspose_conjTranspose,U.right_unitary])
    (by rw [conjTranspose_conjTranspose,U.left_unitary]) ω
  simpa only [conjTranspose_conjTranspose] using h

/-- In the original exchange frame there is precisely one probability
law on the rotated ordered phase family giving a physical plane state.
Conversely every such law gives an original-axis plane ground state. -/
theorem original_plane_mixture_iff {k : ℕ} (hk : 0<k) (J : Fin 3 → ℝ)
    {π : Equiv.Perm (Fin 3)} (U : SpinAxisChange π) {g z : ℝ} (hg : 0<g) (hz : 0<z) (h1 : z<1)
    (j0 : J (π 0)=g*(1+z)) (j1 : J (π 1)=g*(1-z)) (j2 : J (π 2)=g*((z^2-1)/2))
    (ω : InfiniteSpinState (Plane × Fin k)) :
    OriginalPlaneGround ω J ↔ ∃! μ : ProbabilityMeasure ConditionalTriple,
      ∃ hμ : ∀ᵐ D ∂(μ : Measure ConditionalTriple), IsPhaseDensity z D.val,
        ω=rotatedPlaneState U.matrix U.left_unitary (mixedSpinState z μ hμ (fun j => planeColour j.1)) := by
  let pull := rotatedPlaneState U.matrixᴴ (by rw [conjTranspose_conjTranspose,U.right_unitary])
    (A:=Plane × Fin k)
  constructor
  · intro H
    obtain ⟨μ,⟨hs,rep⟩,unique⟩ := triangular_infinite_mixture hk z hz h1 (pull ω)
      (plane_pullback_at ω J U hg j0 j1 j2 H)
    have eq := state_eq_of_phase_law rep
      (show RepresentsPlane (mixedSpinState z μ hs (fun j : Plane × Fin k => planeColour j.1)) μ from fun _ _ _ _ => rfl)
    refine ⟨μ,⟨hs,(redo_rotation U ω).symm.trans (congrArg (rotatedPlaneState U.matrix U.left_unitary) eq)⟩,?_⟩
    rintro ν ⟨hn,he⟩
    apply unique ν
    refine ⟨hn,?_⟩
    have ep := (congrArg pull he).trans (undo_rotation U.matrix U.left_unitary U.right_unitary _)
    rw [ep]
    intro n f s t
    rfl
  · rintro ⟨μ,⟨hs,rfl⟩,_⟩
    exact plane_pushforward_at _ J U j0 j1 j2 (mixedPlane_frustrationFree k z μ hs)

private theorem rotated_blend {k : ℕ} (V : QubitOp) (vl : Vᴴ*V=1)
    {ω η ξ : InfiniteSpinState (Plane × Fin k)} {a b : ℝ≥0∞} (h : planeBlend k ω η ξ a b) :
    planeBlend k (rotatedPlaneState V vl ω) (rotatedPlaneState V vl η) (rotatedPlaneState V vl ξ) a b := by
  intro n f s t
  have eq : ω.density f=(a.toReal:ℂ) • η.density f+(b.toReal:ℂ) • ξ.density f := by
    ext s t; exact h n f s t
  simp only [rotatedPlaneState_density,eq,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  rfl

def OriginalExtremePlane {k : ℕ} (J : Fin 3 → ℝ) (ω : InfiniteSpinState (Plane × Fin k)) :=
  OriginalPlaneGround ω J ∧ ∀ (η ξ : InfiniteSpinState (Plane × Fin k)) (a b : ℝ≥0∞),
    a≠0 → b≠0 → a+b=1 → OriginalPlaneGround η J → OriginalPlaneGround ξ J →
    planeBlend k ω η ξ a b → η=ω

/-- The extremal original-axis frustration-free states are exactly the
rotated coherent products, in both directions. -/
theorem original_plane_extremal {k : ℕ} (hk : 0<k) (J : Fin 3 → ℝ)
    {π : Equiv.Perm (Fin 3)} (U : SpinAxisChange π) {g z : ℝ} (hg : 0<g) (hz : 0<z) (h1 : z<1)
    (j0 : J (π 0)=g*(1+z)) (j1 : J (π 1)=g*(1-z)) (j2 : J (π 2)=g*((z^2-1)/2))
    (ω : InfiniteSpinState (Plane × Fin k)) :
    OriginalExtremePlane J ω ↔ ∃ (D : Fin 3 → QubitOp) (hd : IsPhaseDensity z D),
      ω=rotatedPlaneState U.matrix U.left_unitary (coherentPlaneState k z D hd) := by
  let push := rotatedPlaneState U.matrix U.left_unitary (A:=Plane × Fin k)
  let pull := rotatedPlaneState U.matrixᴴ (by rw [conjTranspose_conjTranspose,U.right_unitary])
    (A:=Plane × Fin k)
  have pp (η) : push (pull η)=η := redo_rotation U η
  have pr (η) : pull (push η)=η := undo_rotation U.matrix U.left_unitary U.right_unitary η
  have P (η) := plane_pushforward_at (k:=k) η J U j0 j1 j2
  have Q (η) := plane_pullback_at (k:=k) η J U hg j0 j1 j2
  constructor
  · intro h
    have ext : ExtremePlane z (pull ω) := by
      refine ⟨Q _ h.1,?_⟩
      intro η ξ a b ha hb hab hη hξ eq
      have eb : planeBlend k (push (pull ω)) (push η) (push ξ) a b := rotated_blend U.matrix U.left_unitary eq
      rw [pp] at eb
      exact (pr η).symm.trans (congrArg pull (h.2 _ _ _ _ ha hb hab (P _ hη) (P _ hξ) eb))
    obtain ⟨D,hd,e⟩ := (triangular_extremal hk z hz h1 _).mp ext
    exact ⟨D,hd,(pp ω).symm.trans (congrArg push e)⟩
  · rintro ⟨D,hd,rfl⟩
    let η := coherentPlaneState k z D hd
    have H := (triangular_extremal hk z hz h1 η).mpr ⟨D,hd,rfl⟩
    refine ⟨P η H.1,?_⟩
    intro ξ τ a b ha hb hab hξ hτ eq
    have eb : planeBlend k (pull (push η)) (pull ξ) (pull τ) a b := rotated_blend U.matrixᴴ _ eq
    rw [pr] at eb
    exact (pp ξ).symm.trans (congrArg push (H.2 _ _ _ _ ha hb hab (Q _ hξ) (Q _ hτ) eb))

end Baxter.XYZ

