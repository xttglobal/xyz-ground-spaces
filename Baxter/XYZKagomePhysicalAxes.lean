/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZRotatedGround

noncomputable section
open Matrix
open scoped ComplexOrder
namespace Baxter.XYZ

private theorem conjugated_energySpace {V : Type*} [Fintype V] [DecidableEq V]
    (R H : Matrix V V ℂ) (E : ℂ) (hr : Rᴴ*R=1) (hr' : R*Rᴴ=1) :
    energySpace (R*H*Rᴴ) E = (energySpace H E).map R.mulVecLin := by
  ext v
  change v∈energySpace (R*H*Rᴴ) E ↔ ∃ w,w∈energySpace H E ∧ R *ᵥ w=v
  constructor
  · intro hv
    refine ⟨Rᴴ *ᵥ v,?_,by rw [mulVec_mulVec,hr',one_mulVec]⟩
    rw [mem_energySpace] at hv ⊢
    have he := congrArg (Rᴴ *ᵥ ·) hv
    rw [mulVec_mulVec,mulVec_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,hr,one_mul] at he
    exact (mulVec_mulVec _ _ _).trans he
  · rintro ⟨w,hw,rfl⟩
    rw [mem_energySpace] at hw ⊢
    rw [mulVec_mulVec,Matrix.mul_assoc,hr,mul_one,← mulVec_mulVec,hw,mulVec_smul]

/-- The positive shifted Hamiltonian has an attained zero eigenvalue in
the original exchange axes. Its eigenspace is the unitary image of the
normalized kagome ground space at the specified physical parameter. -/
theorem kagome_physical_axes (x y : ℕ) [NeZero x] [NeZero y] (J : Fin 3 → ℝ)
    (hn : ∀ i,J i≠0) (hd : Function.Injective J) (hl : J 0*J 1+J 1*J 2+J 2*J 0=0)
    (hs : 0<J 0+J 1+J 2) :
    let H := kagomeBondSum x y (J 0) (J 1) (J 2)
    let E : ℂ := -(x*y:ℂ)/2*((J 0:ℂ)+J 1+J 2)
    (H-E • 1).PosSemidef ∧ (∃ v ≠ (0 : Word (Edge x y) → ℂ), H *ᵥ v=E • v) ∧
    ∃ (π : Equiv.Perm (Fin 3)) (U : SpinAxisChange π) (g z : ℝ), 0<g ∧ 0<z ∧ z<1 ∧
      J (π 0)=g*(1+z) ∧ J (π 1)=g*(1-z) ∧ J (π 2)=g*((z^2-1)/2) ∧
      energySpace H E=(kagomeGround x y z).map (spinRotation U (Edge x y)).mulVecLin := by
  obtain ⟨π,g,z,hg,hz,h1,j₀,j₁,j₂⟩ := physical_exchange_parameters J hn hd hl hs
  obtain ⟨U⟩ := spinAxisChange_nonempty π
  let K (i : Fin 3) : ℂ := J (π i)
  let B := kagomeBondSum x y (K 0) (K 1) (K 2)
  let R := spinRotation U (Edge x y)
  let E : ℂ := -(x*y:ℂ)/2*((J 0:ℂ)+J 1+J 2)
  have j0 : K 0=(g:ℂ)*(1+(z:ℂ)) := by dsimp only [K]; exact_mod_cast j₀
  have j1 : K 1=(g:ℂ)*(1-(z:ℂ)) := by dsimp only [K]; exact_mod_cast j₁
  have j2 : K 2=(g:ℂ)*(((z:ℂ)^2-1)/2) := by dsimp only [K]; exact_mod_cast j₂
  have sumJ : K 0+K 1+K 2=(J 0:ℂ)+J 1+J 2 := by
    simpa only [K,Fin.sum_univ_three,add_assoc] using Equiv.sum_comp π (fun i => (J i:ℂ))
  have he : E=(g:ℂ)*kagomeEnergy x y z := by
    dsimp only [E]
    rw [←sumJ,j0,j1,j2]
    unfold kagomeEnergy exchangeSum
    ring
  have hB : B=(g:ℂ) • kagomeH x y z := by
    dsimp only [B]
    rw [j0,j1,j2,kagome_scaled_bonds]
  have hb : R*B*Rᴴ=kagomeBondSum x y (J 0) (J 1) (J 2) := by
    simpa only [K,Equiv.apply_symm_apply] using rotate_kagome_hamiltonian x y U K
  obtain ⟨hu,hu'⟩ := spinRotation_unitary (I:=Edge x y) U
  change Rᴴ*R=1 at hu
  change R*Rᴴ=1 at hu'
  have H := kagome_original_energy x y g z hg hz.le
  dsimp only at H
  rw [←j0,←j1,←j2,sumJ] at H
  change (B-E • 1).PosSemidef ∧ ∃ v≠0,B *ᵥ v=E • v at H
  dsimp only
  rw [←hb]
  refine ⟨?_,?_,π,U,g,z,hg,hz,h1,j₀,j₁,j₂,?_⟩
  · rw [shift_rotation _ _ E hu']
    exact H.1.mul_mul_conjTranspose_same _
  · obtain ⟨v,hv,ev⟩ := H.2
    refine ⟨R *ᵥ v,?_,?_⟩
    · intro eq
      have h := congrArg (Rᴴ *ᵥ ·) eq
      rw [mulVec_mulVec,hu,one_mulVec,mulVec_zero] at h
      exact hv h
    · rw [mulVec_mulVec,Matrix.mul_assoc,hu,mul_one,← mulVec_mulVec,ev,mulVec_smul]
  · rw [conjugated_energySpace R B E hu hu']
    apply congrArg (Submodule.map R.mulVecLin)
    ext w
    rw [hB,he]
    simp only [kagomeGround,mem_energySpace,smul_mulVec,←smul_smul]
    exact (smul_right_injective _ (by exact_mod_cast hg.ne' : (g:ℂ)≠0)).eq_iff

end Baxter.XYZ
