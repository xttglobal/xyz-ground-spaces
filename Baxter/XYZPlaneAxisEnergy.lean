/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZPlaneAxisMixtures
import Baxter.XYZInvariantMinimizers

noncomputable section
open Matrix
namespace Baxter.XYZ

private def faceAtOrigin {k : ℕ} (t : Bool × (Fin 3 → Fin k)) : Face (Plane × Fin k) :=
  constituentFace (triangularFace (x:=0) (y:=0) (dvd_zero _) (dvd_zero _) (0,t.1)) t.2

/-- The physical triangle excess density with unpermuted exchange
constants, summed over the two face orientations at the origin. -/
def originalPlaneEnergyExcess {k : ℕ} (J : Fin 3 → ℝ) (ω : InfiniteSpinState (Plane × Fin k)) : ℝ :=
  (1/(2*k))*∑ t : Bool × (Fin 3 → Fin k),(localExpectation (ω.density (faceAtOrigin t))
    (liftFace (Function.Embedding.refl (Fin 3)) ((show Matrix Triple Triple ℂ from triangle (J 0) (J 1) (J 2))-
      (-((J 0:ℂ)+J 1+J 2)/4) • 1))).re

private theorem identity_face_excess (z : ℝ) :
    liftFace (Function.Embedding.refl (Fin 3)) (h z-e z • 1)=faceWordExcess z := by
  ext s t
  have same : (fun i : Outside (Function.Embedding.refl (Fin 3)) => s i.val)=(fun i => t i.val) := by
    funext i; exact (i.property ⟨i.val,rfl⟩).elim
  simp [liftFace,Matrix.kroneckerMap_apply,split_apply,Matrix.one_apply,same,faceWordExcess,wordTriple]

private theorem face_expectation_conjugate {I : Type*} [Fintype I] [DecidableEq I]
    (D R A : Matrix I I ℂ) : localExpectation D (R*A*Rᴴ)=localExpectation (Rᴴ*D*R) A := by
  simp only [expectation_apply]
  calc
    _ = (D*R*A*Rᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = (Rᴴ*(D*R*A)).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

theorem original_plane_excess_scale {k : ℕ} (J : Fin 3 → ℝ) {π : Equiv.Perm (Fin 3)}
    (U : SpinAxisChange π) {g z : ℝ}
    (j0 : J (π 0)=g*(1+z)) (j1 : J (π 1)=g*(1-z)) (j2 : J (π 2)=g*((z^2-1)/2))
    (ω : InfiniteSpinState (Plane × Fin k)) :
    originalPlaneEnergyExcess J ω=g*planeEnergyExcess z
      (rotatedPlaneState U.matrixᴴ (by rw [conjTranspose_conjTranspose,U.right_unitary]) ω) := by
  let pull := rotatedPlaneState U.matrixᴴ (by rw [conjTranspose_conjTranspose,U.right_unitary]) ω
  let R := spinRotation U (Fin 3)
  have density (t : Bool × (Fin 3 → Fin k)) :
      pull.density (faceAtOrigin t)=Rᴴ*ω.density (faceAtOrigin t)*R := by
    rw [rotatedPlaneState_density]
    simp only [R,spinRotation,tensor_conjTranspose,conjTranspose_conjTranspose]
  have form := physical_plane_face_rotation (Function.Embedding.refl (Fin 3)) U J g z j0 j1 j2
  rw [identity_face_excess] at form
  change (1/(2*k:ℝ))*(∑ t : Bool × (Fin 3 → Fin k),_) =
    g*((1/(2*k:ℝ))*∑ t : Bool × (Fin 3 → Fin k),(localExpectation (pull.density (faceAtOrigin t)) (faceWordExcess z)).re)
  rw [mul_left_comm g]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [form,face_expectation_conjugate,density,map_smul]
  simp [R]

private theorem rotation_invariant {k : ℕ} (V : QubitOp) (hl : Vᴴ*V=1)
    {ω : InfiniteSpinState (Plane × Fin k)} (hω : TranslationInvariant ω) :
    TranslationInvariant (rotatedPlaneState V hl ω) := by
  intro u I _ _ f
  simp only [rotatedPlaneState_density,hω u f]

/-- On the physical spin plane, the original exchange energy density is
minimal precisely in translation-invariant frustration-free states. -/
theorem original_invariant_energy_minimizers {k : ℕ} (hk : 0<k) (J : Fin 3 → ℝ)
    {π : Equiv.Perm (Fin 3)} (U : SpinAxisChange π) {g z : ℝ} (hg : 0<g) (hz : 0≤z)
    (j0 : J (π 0)=g*(1+z)) (j1 : J (π 1)=g*(1-z)) (j2 : J (π 2)=g*((z^2-1)/2))
    (ω : InfiniteSpinState (Plane × Fin k)) (hi : TranslationInvariant ω) (hp : PhysicalPlaneState ω) :
    (∀ η : InfiniteSpinState (Plane × Fin k),TranslationInvariant η → PhysicalPlaneState η →
      originalPlaneEnergyExcess J ω≤originalPlaneEnergyExcess J η) ↔ OriginalPlaneGround ω J := by
  let pull := rotatedPlaneState U.matrixᴴ (by rw [conjTranspose_conjTranspose,U.right_unitary])
    (A:=Plane × Fin k)
  let push := rotatedPlaneState U.matrix U.left_unitary (A:=Plane × Fin k)
  have scale (η : InfiniteSpinState (Plane × Fin k)) : originalPlaneEnergyExcess J η=g*planeEnergyExcess z (pull η) :=
    original_plane_excess_scale J U j0 j1 j2 η
  have nonneg (η : InfiniteSpinState (Plane × Fin k)) : 0≤originalPlaneEnergyExcess J η := by
    rw [scale]; exact mul_nonneg hg.le (planeEnergyExcess_nonneg _ _)
  have zero (η : InfiniteSpinState (Plane × Fin k)) (ht : TranslationInvariant η) (hs : PhysicalPlaneState η) :
      originalPlaneEnergyExcess J η=0 ↔ OriginalPlaneGround η J := by
    rw [scale,mul_eq_zero,or_iff_right hg.ne',
      planeEnergyExcess_zero_iff hk z (pull η) (rotation_invariant _ _ ht) (rotatedPlaneState_onsite _ _ η hs)]
    constructor
    · intro hf
      have forward := plane_pushforward_at (pull η) J U j0 j1 j2 hf
      simpa only [pull,redo_rotation] using forward
    · exact plane_pullback_at η J U hg j0 j1 j2
  rw [←zero ω hi hp]
  constructor
  · intro h
    obtain ⟨η,ht,hs,hf⟩ := invariant_plane_attains (k:=k) z hz
    have ht' : TranslationInvariant (push η) := rotation_invariant _ _ ht
    have hs' : PhysicalPlaneState (push η) := rotatedPlaneState_onsite _ _ η hs
    exact le_antisymm ((h _ ht' hs').trans_eq ((zero _ ht' hs').mpr
      (plane_pushforward_at η J U j0 j1 j2 hf))) (nonneg ω)
  · intro h η _ _
    rw [h]; exact nonneg η

end Baxter.XYZ

