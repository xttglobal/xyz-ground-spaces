/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZPlaneAxisMixtures
import Baxter.XYZPlaneLimits

noncomputable section
open Matrix MeasureTheory Filter
open scoped Topology ComplexOrder
namespace Baxter.XYZ

def originalTriangularSpace (x y k : ℕ) [NeZero x] [NeZero y] (J : Fin 3 → ℝ) :=
  symmetricSpace (Cell x y) k ⊓ energySpace (triangularBondSum k (J 0) (J 1) (J 2))
    (-(x*y:ℂ)*((k:ℂ)/2)^2*((J 0:ℂ)+J 1+J 2))

/-- Fixing the frame once for all sizes transports the original physical
eigenspaces by the on-site tensor unitary. -/
theorem triangular_frame_ground {x y k : ℕ} [NeZero x] [NeZero y]
    (dx : 3∣x) (dy : 3∣y) (hk : 0<k) (J : Fin 3 → ℝ) {π : Equiv.Perm (Fin 3)}
    (U : SpinAxisChange π) {g z : ℝ} (hg : 0<g) (hz : 0<z) (h1 : z<1)
    (j0 : J (π 0)=g*(1+z)) (j1 : J (π 1)=g*(1-z)) (j2 : J (π 2)=g*((z^2-1)/2)) :
    originalTriangularSpace x y k J=(triangularGround dx dy k z).map (spinRotation U (Cell x y × Fin k)).mulVecLin := by
  let K (i : Fin 3) : ℂ := J (π i)
  let R := spinRotation U (Cell x y × Fin k)
  let H := triangularBondSum (x:=x) (y:=y) k (K 0) (K 1) (K 2)
  have js : K 0+K 1+K 2=(J 0:ℂ)+J 1+J 2 := by
    simpa only [K,Fin.sum_univ_three,add_assoc] using Equiv.sum_comp π (fun i => (J i:ℂ))
  have e₀ : K 0=(g:ℂ)*(1+(z:ℂ)) := by dsimp [K]; exact_mod_cast j0
  have e₁ : K 1=(g:ℂ)*(1-(z:ℂ)) := by dsimp [K]; exact_mod_cast j1
  have e₂ : K 2=(g:ℂ)*(((z:ℂ)^2-1)/2) := by dsimp [K]; exact_mod_cast j2
  have HH := triangular_original_units dx dy hk g z hg hz h1
  dsimp only at HH
  rw [←e₀,←e₁,←e₂,js] at HH
  have rot : R*H*Rᴴ=triangularBondSum (x:=x) (y:=y) k (J 0) (J 1) (J 2) := by
    have ax := Nat.le_of_dvd (NeZero.pos x) dx
    have ay := Nat.le_of_dvd (NeZero.pos y) dy
    simpa only [K,Equiv.apply_symm_apply] using rotate_triangular_hamiltonian (x:=x) (y:=y) (by omega) (by omega) k U K
  unfold originalTriangularSpace
  rw [←rot,rotated_ground_map,HH.2.1,(triangular_finite x y dx dy k hk z hz h1).1]

/-- A normalized positive density matrix supported on a specified physical
finite subspace, with the ordinary partial trace on any embedded cylinder. -/
structure AxesTorusDensity (x y k : ℕ) [NeZero x] [NeZero y] (J : Fin 3 → ℝ) where
  matrix : Matrix (Word (Cell x y × Fin k)) (Word (Cell x y × Fin k)) ℂ
  positive : matrix.PosSemidef
  normalized : matrix.trace=1
  columns : ∀ t,(fun s => matrix s t)∈originalTriangularSpace x y k J

def axesTorusMarginal {I : Type} [Fintype I] [DecidableEq I] {x y k : ℕ} [NeZero x] [NeZero y]
    {J : Fin 3 → ℝ} (D : AxesTorusDensity x y k J) (f : I ↪ (Plane × Fin k)) :=
  if h : Function.Injective (reduceSpin x y ∘ f) then partialDensity ⟨_,h⟩ D.matrix else 0

private theorem conjugate_columns {I : Type} [Fintype I] [DecidableEq I] (U D : Matrix I I ℂ)
    (S : Submodule ℂ (I → ℂ)) (h : ∀ t,(fun s => D s t)∈S) (t : I) :
    (fun s => (U*D*Uᴴ) s t)∈S.map U.mulVecLin := by
  let v (s : I) := (D*Uᴴ) s t
  have eq : v=∑ j,Uᴴ j t • (fun s => D s j) := by
    funext s; simp [v,Matrix.mul_apply,Finset.sum_apply,mul_comm]
  refine ⟨v,eq ▸ S.sum_mem (fun j _ => S.smul_mem _ (h j)),?_⟩
  rw [Matrix.mul_assoc]
  rfl

def pushTorusDensity {x y k : ℕ} [NeZero x] [NeZero y] {dx : 3∣x} {dy : 3∣y} {z : ℝ}
    {J : Fin 3 → ℝ} {π : Equiv.Perm (Fin 3)} (U : SpinAxisChange π)
    (eq : originalTriangularSpace x y k J=(triangularGround dx dy k z).map (spinRotation U _).mulVecLin)
    (D : TorusGroundDensity dx dy k z) : AxesTorusDensity x y k J where
  matrix := spinRotation U _*D.matrix*(spinRotation U _)ᴴ
  positive := D.positive.mul_mul_conjTranspose_same _
  normalized := by rw [Matrix.trace_mul_cycle,(spinRotation_unitary U).1,one_mul,D.normalized]
  columns t := eq ▸ conjugate_columns _ _ _ D.columns t

theorem axes_marginal_rotation {I : Type} [Fintype I] [DecidableEq I] {x y k : ℕ} [NeZero x] [NeZero y]
    {dx : 3∣x} {dy : 3∣y} {z : ℝ} {J : Fin 3 → ℝ} {π : Equiv.Perm (Fin 3)} (U : SpinAxisChange π)
    (eq : originalTriangularSpace x y k J=(triangularGround dx dy k z).map (spinRotation U _).mulVecLin)
    (D : TorusGroundDensity dx dy k z) (f : I ↪ (Plane × Fin k)) :
    axesTorusMarginal (pushTorusDensity U eq D) f=spinRotation U I*torusMarginal D f*(spinRotation U I)ᴴ := by
  classical
  unfold axesTorusMarginal torusMarginal
  split_ifs with h
  · exact partial_rotation ⟨_,h⟩ U.matrix U.left_unitary D.matrix
  · simp

/-- In the original frame every phase law is realized by finite physical
ground densities on arbitrary independently growing three-periodic tori. -/
theorem axes_periodic_phase_limit {k : ℕ} (hk : 0<k) (J : Fin 3 → ℝ) {π : Equiv.Perm (Fin 3)}
    (U : SpinAxisChange π) {g z : ℝ} (hg : 0<g) (hz : 0<z) (h1 : z<1)
    (j0 : J (π 0)=g*(1+z)) (j1 : J (π 1)=g*(1-z)) (j2 : J (π 2)=g*((z^2-1)/2))
    (μ : ProbabilityMeasure ConditionalTriple) (hs : ∀ᵐ D ∂(μ : Measure ConditionalTriple), IsPhaseDensity z D.val)
    (x y : ℕ → ℕ) [∀ n,NeZero (x n)] [∀ n,NeZero (y n)] (dx : ∀ n,3∣x n) (dy : ∀ n,3∣y n)
    (hx : Tendsto x atTop atTop) (hy : Tendsto y atTop atTop) :
    ∃ D : ∀ n,AxesTorusDensity (x n) (y n) k J,∀ {I : Type} [Fintype I] [DecidableEq I] (f : I ↪ (Plane × Fin k)),
      ∀ᶠ n in atTop,axesTorusMarginal (D n) f=(rotatedPlaneState U.matrix U.left_unitary
        (mixedSpinState z μ hs (fun j : Plane × Fin k => planeColour j.1))).density f := by
  let eq (n) := triangular_frame_ground (dx n) (dy n) hk J U hg hz h1 j0 j1 j2
  refine ⟨fun n => pushTorusDensity U (eq n) (mixedTorusDensity (dx n) (dy n) hk z μ hs),?_⟩
  intro I _ _ f
  filter_upwards [mixed_periodic_limit hk z μ hs x y dx dy hx hy f] with n hn
  rw [axes_marginal_rotation,hn,rotatedPlaneState_density]
  rfl

def pullTorusDensity {x y k : ℕ} [NeZero x] [NeZero y] {dx : 3∣x} {dy : 3∣y} {z : ℝ}
    {J : Fin 3 → ℝ} {π : Equiv.Perm (Fin 3)} (U : SpinAxisChange π)
    (eq : originalTriangularSpace x y k J=(triangularGround dx dy k z).map (spinRotation U _).mulVecLin)
    (D : AxesTorusDensity x y k J) : TorusGroundDensity dx dy k z where
  matrix := (spinRotation U _)ᴴ*D.matrix*spinRotation U _
  positive := by simpa only [conjTranspose_conjTranspose] using D.positive.mul_mul_conjTranspose_same (spinRotation U _)ᴴ
  normalized := by rw [Matrix.trace_mul_cycle,(spinRotation_unitary U).2,one_mul,D.normalized]
  columns t := by
    let R := spinRotation U (Cell x y × Fin k)
    have h := conjugate_columns Rᴴ D.matrix _ D.columns t
    rw [eq] at h
    obtain ⟨_,⟨w,hw,rfl⟩,eqw⟩ := h
    change Rᴴ *ᵥ (R *ᵥ w)=(fun s => (Rᴴ*D.matrix*Rᴴᴴ) s t) at eqw
    rw [Matrix.mulVec_mulVec,(spinRotation_unitary U).1,one_mulVec,conjTranspose_conjTranspose] at eqw
    exact eqw ▸ hw

theorem pull_marginal_rotation {I : Type} [Fintype I] [DecidableEq I] {x y k : ℕ} [NeZero x] [NeZero y]
    {dx : 3∣x} {dy : 3∣y} {z : ℝ} {J : Fin 3 → ℝ} {π : Equiv.Perm (Fin 3)} (U : SpinAxisChange π)
    (eq : originalTriangularSpace x y k J=(triangularGround dx dy k z).map (spinRotation U _).mulVecLin)
    (D : AxesTorusDensity x y k J) (f : I ↪ (Plane × Fin k)) :
    torusMarginal (pullTorusDensity U eq D) f=(spinRotation U I)ᴴ*axesTorusMarginal D f*spinRotation U I := by
  classical
  unfold axesTorusMarginal torusMarginal
  split_ifs with h
  · have H := partial_rotation (I:=I) (J:=Cell x y × Fin k) ⟨_,h⟩ U.matrixᴴ
      (by rw [conjTranspose_conjTranspose,U.right_unitary]) D.matrix
    change partialDensity _ (siteTensor (fun _ => U.matrixᴴ)*D.matrix*(siteTensor (fun _ => U.matrixᴴ))ᴴ)=
      siteTensor (fun _ => U.matrixᴴ)*partialDensity _ D.matrix*(siteTensor (fun _ => U.matrixᴴ))ᴴ at H
    simpa only [pullTorusDensity,spinRotation,←tensor_conjTranspose,conjTranspose_conjTranspose] using H
  · simp

/-- Every locally convergent sequence of periodic original-axis ground
states has frustration-free limiting densities in those same axes. -/
theorem axes_periodic_limits_ground {k : ℕ} (hk : 0<k) (J : Fin 3 → ℝ) {π : Equiv.Perm (Fin 3)}
    (U : SpinAxisChange π) {g z : ℝ} (hg : 0<g) (hz : 0<z) (h1 : z<1)
    (j0 : J (π 0)=g*(1+z)) (j1 : J (π 1)=g*(1-z)) (j2 : J (π 2)=g*((z^2-1)/2))
    (x y : ℕ → ℕ) [∀ n,NeZero (x n)] [∀ n,NeZero (y n)] (dx : ∀ n,3∣x n) (dy : ∀ n,3∣y n)
    (D : ∀ n,AxesTorusDensity (x n) (y n) k J) (ω : InfiniteSpinState (Plane × Fin k))
    (lim : ∀ T : Finset Plane,∀ s t,Tendsto (fun n => axesTorusMarginal (D n) (patchSites T k) s t)
      atTop (𝓝 (ω.density (patchSites T k) s t))) : OriginalPlaneGround ω J := by
  let eq (n) := triangular_frame_ground (dx n) (dy n) hk J U hg hz h1 j0 j1 j2
  let η := rotatedPlaneState U.matrixᴴ (by rw [conjTranspose_conjTranspose,U.right_unitary]) ω
  have state : InfiniteFrustrationFree η z := by
    apply periodic_limits_frustrationFree hk z hz h1 x y dx dy (fun n => pullTorusDensity U (eq n) (D n))
    intro T s t
    let R := spinRotation U (T × Fin k)
    have m : Tendsto (fun n => axesTorusMarginal (D n) (patchSites T k)) atTop (𝓝 (ω.density (patchSites T k))) :=
      tendsto_pi_nhds.mpr fun s => tendsto_pi_nhds.mpr fun t => lim T s t
    have l := ((tendsto_const_nhds (x:=Rᴴ)).mul m).mul (tendsto_const_nhds (x:=R))
    have h := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp l s)) t
    simp only [pull_marginal_rotation]
    change Tendsto _ _ (𝓝 ((siteTensor (fun _ : T × Fin k => U.matrixᴴ)*ω.density (patchSites T k)*(siteTensor (fun _ : T × Fin k => U.matrixᴴ))ᴴ) s t))
    simpa only [R,spinRotation,←tensor_conjTranspose,conjTranspose_conjTranspose] using h
  exact (redo_rotation U ω) ▸ plane_pushforward_at η J U j0 j1 j2 state

end Baxter.XYZ

