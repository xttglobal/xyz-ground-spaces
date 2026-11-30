/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZPlaneRotation
import Baxter.XYZPlaneProducts

noncomputable section
open Matrix
namespace Baxter.XYZ

/-- Local spin constraints with the original physical bonds and spin-half
triangle energy, for every choice of a constituent spin at the three sites. -/
def OriginalPlaneGround {k : ℕ} (ω : InfiniteSpinState (Plane × Fin k)) (J : Fin 3 → ℝ) :=
  ∀ (R : Finset Plane) t,
    let v := fun s => ω.density (patchSites R k) s t
    OnsiteSymmetric v ∧ ∀ f : Face (R × Fin k),
      (∃ q : Plane × Bool, ∃ π : Equiv.Perm (Fin 3), ∀ i,(f i).1.val=triSites q (π i)) →
      liftFace f ((show Matrix Triple Triple ℂ from triangle (J 0) (J 1) (J 2))-(-((J 0:ℂ)+J 1+J 2)/4) • 1) *ᵥ v=0

theorem physical_plane_face_rotation {I : Type*} [Fintype I] [DecidableEq I] (f : Face I)
    {π : Equiv.Perm (Fin 3)} (U : SpinAxisChange π) (J : Fin 3 → ℝ) (g z : ℝ)
    (j0 : J (π 0)=g*(1+z)) (j1 : J (π 1)=g*(1-z)) (j2 : J (π 2)=g*((z^2-1)/2)) :
    let R := spinRotation U I
    liftFace f ((show Matrix Triple Triple ℂ from triangle (J 0) (J 1) (J 2))-(-((J 0:ℂ)+J 1+J 2)/4) • 1)=
      R*((g:ℂ) • liftFace f (h z-e z • 1))*Rᴴ := by
  let K (i : Fin 3) : ℂ := J (π i)
  have x : K 0=(g:ℂ)*(1+z) := by dsimp only [K]; exact_mod_cast j0
  have y : K 1=(g:ℂ)*(1-z) := by dsimp only [K]; exact_mod_cast j1
  have d : K 2=(g:ℂ)*(((z:ℂ)^2-1)/2) := by dsimp only [K]; exact_mod_cast j2
  have sumJ : K 0+K 1+K 2=(J 0:ℂ)+J 1+J 2 := by
    simpa only [K,Fin.sum_univ_three,add_assoc] using Equiv.sum_comp π (fun i => (J i:ℂ))
  have energy : -((J 0:ℂ)+J 1+J 2)/4=(g:ℂ)*e z := by
    rw [←sumJ,x,y,d]
    unfold e Baxter.XYZTriangle.energy
    ring
  have scale : (g:ℂ) • liftFace f (h z)=liftFace f (triangle (K 0) (K 1) (K 2)) := by
    rw [x,y,d]
    simp only [h,face_is_sum_of_bonds,scale_bond,smul_add]
  let R := spinRotation U I
  have un : R*Rᴴ=1 := (spinRotation_unitary U).2
  have rot (i j : Fin 3) (h : i≠j) :
      R*bondAt (K 0) (K 1) (K 2) (f i) (f j)*Rᴴ=bondAt (J 0) (J 1) (J 2) (f i) (f j) := by
    simpa only [K,Equiv.apply_symm_apply] using rotate_bond U K (f i) (f j) (f.injective.ne h)
  dsimp only
  rw [lift_shift,lift_shift,smul_sub,smul_smul,scale,energy,←shift_rotation _ _ _ un]
  congr 1
  simp only [face_is_sum_of_bonds,Matrix.mul_add,Matrix.add_mul,rot 0 1 (by decide),
    rot 1 2 (by decide),rot 2 0 (by decide)]

/-- The fixed choice of physical spin frame pulls the original constraints
back to the normalized face equations. -/
theorem plane_pullback_at {k : ℕ} (ω : InfiniteSpinState (Plane × Fin k)) (J : Fin 3 → ℝ)
    {π : Equiv.Perm (Fin 3)} (U : SpinAxisChange π) {g z : ℝ} (hg : 0<g)
    (j0 : J (π 0)=g*(1+z)) (j1 : J (π 1)=g*(1-z)) (j2 : J (π 2)=g*((z^2-1)/2))
    (hω : OriginalPlaneGround ω J) :
    InfiniteFrustrationFree (rotatedPlaneState U.matrixᴴ (by rw [conjTranspose_conjTranspose,U.right_unitary]) ω) z := by
  have hu : U.matrixᴴᴴ*U.matrixᴴ=1 := by rw [conjTranspose_conjTranspose,U.right_unitary]
  let η := rotatedPlaneState U.matrixᴴ hu ω
  intro T t
  refine ⟨rotatedPlaneState_onsite U.matrixᴴ hu ω (fun R s => (hω R s).1) T t,?_⟩
  intro f hf
  let A := liftFace f (h z-e z • 1)
  let B := liftFace f ((show Matrix Triple Triple ℂ from triangle (J 0) (J 1) (J 2))-(-((J 0:ℂ)+J 1+J 2)/4) • 1)
  let R := spinRotation U (T × Fin k)
  let D := ω.density (patchSites T k)
  have zero : B*D=0 := by ext s t; exact congrFun ((hω T t).2 f hf) s
  have rot : B=R*((g:ℂ) • A)*Rᴴ := physical_plane_face_rotation f U J g z j0 j1 j2
  have un : Rᴴ*R=1 := (spinRotation_unitary U).1
  have eη : η.density (patchSites T k)=Rᴴ*D*R := by
    rw [rotatedPlaneState_density]
    change _=(siteTensor (fun _ : T × Fin k => U.matrix))ᴴ*D*(siteTensor (fun _ => U.matrix))
    rw [tensor_conjTranspose,tensor_conjTranspose]
    simp only [conjTranspose_conjTranspose,D]
  have he : (g:ℂ) • (A*(Rᴴ*D*R))=0 := by
    calc _ = Rᴴ*(B*D)*R := by
            rw [rot]
            simp only [Matrix.smul_mul,Matrix.mul_smul]
            congr 1
            simp only [←Matrix.mul_assoc,un,one_mul]
         _ = 0 := by rw [zero,mul_zero,zero_mul]
  have hA : A*(η.density (patchSites T k))=0 := by
    rw [eη]
    exact (smul_eq_zero.mp he).resolve_left (by exact_mod_cast hg.ne')
  funext s
  exact congrFun (congrFun hA s) t

/-- The same spin frame sends each normalized ground state to a locally
physical ground state in the original exchange axes. -/
theorem plane_pushforward_at {k : ℕ} (ω : InfiniteSpinState (Plane × Fin k)) (J : Fin 3 → ℝ)
    {π : Equiv.Perm (Fin 3)} (U : SpinAxisChange π) {g z : ℝ}
    (j0 : J (π 0)=g*(1+z)) (j1 : J (π 1)=g*(1-z)) (j2 : J (π 2)=g*((z^2-1)/2))
    (hω : InfiniteFrustrationFree ω z) :
    OriginalPlaneGround (rotatedPlaneState U.matrix U.left_unitary ω) J := by
  intro T t
  refine ⟨rotatedPlaneState_onsite U.matrix U.left_unitary ω (fun R s => (hω R s).1) T t,?_⟩
  intro f hf
  let A := liftFace f (h z-e z • 1)
  let B := liftFace f ((show Matrix Triple Triple ℂ from triangle (J 0) (J 1) (J 2))-(-((J 0:ℂ)+J 1+J 2)/4) • 1)
  let R := spinRotation U (T × Fin k)
  let D := ω.density (patchSites T k)
  have zero : A*D=0 := by ext s t; exact congrFun ((hω T t).2 f hf) s
  have rot : B=R*((g:ℂ) • A)*Rᴴ := physical_plane_face_rotation f U J g z j0 j1 j2
  have un : Rᴴ*R=1 := (spinRotation_unitary U).1
  have res : B*(R*D*Rᴴ)=0 := by
    rw [rot]
    calc _ = (g:ℂ) • (R*((A*D)*Rᴴ)) := by
                simp only [Matrix.mul_smul,Matrix.smul_mul]
                congr 1
                simp only [Matrix.mul_assoc,show Rᴴ*(R*(D*Rᴴ))=D*Rᴴ by rw [←Matrix.mul_assoc,un,one_mul]]
         _ = 0 := by rw [zero,zero_mul,mul_zero,smul_zero]
  funext s
  exact congrFun (congrFun res s) t

/-- Pulling a physical-axis plane ground state back by the on-site unitary
gives a consistent plane ground state for the normalized parameter. -/
theorem original_plane_pullback {k : ℕ} (ω : InfiniteSpinState (Plane × Fin k)) (J : Fin 3 → ℝ)
    (hn : ∀ i,J i≠0) (hd : Function.Injective J) (hl : J 0*J 1+J 1*J 2+J 2*J 0=0)
    (hs : 0<J 0+J 1+J 2) (hω : OriginalPlaneGround ω J) :
    ∃ (π : Equiv.Perm (Fin 3)) (U : SpinAxisChange π) (g z : ℝ), 0<g ∧ 0<z ∧ z<1 ∧
      J (π 0)=g*(1+z) ∧ J (π 1)=g*(1-z) ∧ J (π 2)=g*((z^2-1)/2) ∧
      InfiniteFrustrationFree (rotatedPlaneState U.matrixᴴ (by rw [conjTranspose_conjTranspose,U.right_unitary]) ω) z := by
  obtain ⟨π,g,z,hg,hz,h1,j0,j1,j2⟩ := physical_exchange_parameters J hn hd hl hs
  obtain ⟨U⟩ := spinAxisChange_nonempty π
  exact ⟨π,U,g,z,hg,hz,h1,j0,j1,j2,plane_pullback_at ω J U hg j0 j1 j2 hω⟩

end Baxter.XYZ
