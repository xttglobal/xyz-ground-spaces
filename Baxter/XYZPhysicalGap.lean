/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZRotatedGround
import Baxter.XYZGapBound
import Baxter.XYZTrianglePolarization
import Baxter.XYZPhysicalTriangleDefect

noncomputable section
open Matrix
open scoped ComplexOrder
namespace Baxter.XYZ

/-- Variational excitation gap in the physical symmetric spin space. -/
def physicalSpinGap {I : Type*} [Fintype I] [DecidableEq I] (k : ℕ)
    (H : Matrix (Word (I × Fin k)) (Word (I × Fin k)) ℂ) (E : ℂ) : ℝ :=
  sInf {r : ℝ | ∃ v : Word (I × Fin k) → ℂ, OnsiteSymmetric v ∧ v≠0 ∧
    (∀ w∈symmetricSpace I k ⊓ energySpace H E, star w ⬝ᵥ v=0) ∧
    r=(star v ⬝ᵥ ((H-E • 1) *ᵥ v)).re/(star v ⬝ᵥ v).re}

private theorem rotated_scale_trial {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}
    {π : Equiv.Perm (Fin 3)} (U : SpinAxisChange π)
    (A : Matrix (Word (I × Fin k)) (Word (I × Fin k)) ℂ) (E : ℂ)
    (g C : ℝ) (hg : 0<g) (hA : (A-E • 1).PosSemidef) {v : Word (I × Fin k) → ℂ}
    (hs : OnsiteSymmetric v) (hv : v≠0) (ho : ∀ w∈symmetricSpace I k ⊓ energySpace A E,star w ⬝ᵥ v=0)
    (he : (star v ⬝ᵥ ((A-E • 1)*ᵥ v)).re ≤ C*(star v ⬝ᵥ v).re) :
    let R := spinRotation U (I × Fin k)
    physicalSpinGap k (R*((g:ℂ) • A)*Rᴴ) ((g:ℂ)*E) ≤ g*C := by
  let R := spinRotation U (I × Fin k)
  let H := R*((g:ℂ) • A)*Rᴴ
  let F := (g:ℂ)*E
  let L := A-E • 1
  obtain ⟨hu,hu'⟩ := spinRotation_unitary (I:=I × Fin k) U
  change Rᴴ*R=1 at hu
  change R*Rᴴ=1 at hu'
  have unitDot (a b : Word (I × Fin k) → ℂ) :
      star (R *ᵥ a) ⬝ᵥ (R *ᵥ b) = star a ⬝ᵥ b := by
    rw [star_mulVec,dotProduct_mulVec,vecMul_vecMul,hu,vecMul_one]
  have shift : H-F • 1 = (g:ℂ) • (R*L*Rᴴ) := by
    dsimp only [H]
    rw [shift_rotation _ _ _ hu']
    simp only [F,L,←smul_smul,←smul_sub,Matrix.mul_smul,Matrix.smul_mul]
  have pos : (H-F • 1).PosSemidef := shift ▸ (hA.mul_mul_conjTranspose_same R).smul
    (Complex.zero_le_real.mpr hg.le)
  have ground : symmetricSpace I k ⊓ energySpace H F =
      (symmetricSpace I k ⊓ energySpace A E).map R.mulVecLin := by
    dsimp only [H]
    rw [rotated_ground_map k U]
    have eq : energySpace ((g:ℂ) • A) F=energySpace A E := by
      ext w
      simp only [F,mem_energySpace,smul_mulVec,← smul_smul]
      exact (smul_right_injective _ (by exact_mod_cast hg.ne' : (g:ℂ)≠0)).eq_iff
    rw [eq]
  let u := R *ᵥ v
  have nu : 0<(star u ⬝ᵥ u).re := by
    rw [show star u ⬝ᵥ u=star v ⬝ᵥ v from unitDot v v]
    exact (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hv)).1
  have ene : (star u ⬝ᵥ ((H-F • 1)*ᵥ u)).re = g*(star v ⬝ᵥ (L*ᵥ v)).re := by
    dsimp only [u]
    rw [shift,smul_mulVec,mulVec_mulVec,Matrix.mul_assoc,hu,mul_one,←mulVec_mulVec,
      dotProduct_smul,unitDot,smul_eq_mul,Complex.re_ofReal_mul]
  change physicalSpinGap k H F≤_
  apply le_trans (b:=(star u ⬝ᵥ ((H-F • 1)*ᵥ u)).re/(star u ⬝ᵥ u).re)
  · apply csInf_le
    · refine ⟨0,?_⟩
      rintro a ⟨w,_,_,_,rfl⟩
      exact div_nonneg (Complex.nonneg_iff.mp (pos.dotProduct_mulVec_nonneg w)).1
        (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg w)).1
    · refine ⟨u,tensor_rotates_onsite _ hs,?_,?_,rfl⟩
      · intro eq
        simp [eq] at nu
      · intro w hw
        rw [ground] at hw
        obtain ⟨b,hb,rfl⟩ := hw
        exact (unitDot b v).trans (ho b hb)
  · apply (div_le_iff₀ nu).mpr
    rw [ene,show star u ⬝ᵥ u=star v ⬝ᵥ v from unitDot v v,mul_assoc]
    exact mul_le_mul_of_nonneg_left he hg.le

/-- The finite-volume excitation energy is bounded by the chord squared
times three operator norms of the physical spin-k/2 triangle defect. -/
theorem triangular_physical_gap_chord {k : ℕ} (hk : 0<k) (J : Fin 3 → ℝ) (hn : ∀ i,J i≠0)
    (hd : Function.Injective J) (hl : J 0*J 1+J 1*J 2+J 2*J 0=0) (hs : 0<J 0+J 1+J 2) :
    ∀ (x y : ℕ) [NeZero x] [NeZero y], 3∣x → 3∣y → 4≤max x y →
      physicalSpinGap k (triangularBondSum (x:=x) (y:=y) k (J 0) (J 1) (J 2))
        (-(x*y:ℂ)*((k:ℂ)/2)^2*((J 0:ℂ)+J 1+J 2)) ≤
          3*‖physicalTriangleDefect k J‖*(waveStep (max x y))^2 := by
  obtain ⟨π,g,z,hg,hz,h1,hx',hy',hz'⟩ := physical_exchange_parameters J hn hd hl hs
  obtain ⟨U⟩ := spinAxisChange_nonempty π
  obtain ⟨b,bs,bn,be⟩ := single_triangle_norm_witness hk z hz.le h1.le
  have bound := rotated_triangle_witness_bound hk J U hg hx' hy' hz' bs bn be
  intro x y _ _ hx hy hL
  let K (i : Fin 3) : ℂ := J (π i)
  let R := spinRotation U (Cell x y × Fin k)
  have hK₀ : K 0=(g:ℂ)*(1+(z:ℂ)) := by dsimp only [K]; exact_mod_cast hx'
  have hK₁ : K 1=(g:ℂ)*(1-(z:ℂ)) := by dsimp only [K]; exact_mod_cast hy'
  have hK₂ : K 2=(g:ℂ)*(((z:ℂ)^2-1)/2) := by dsimp only [K]; exact_mod_cast hz'
  have es : K 0+K 1+K 2 = (J 0:ℂ)+J 1+J 2 := by
    simpa only [K,Fin.sum_univ_three,add_assoc] using Equiv.sum_comp π (fun i => (J i:ℂ))
  have ee : -(x*y:ℂ)*((k:ℂ)/2)^2*((J 0:ℂ)+J 1+J 2) = (g:ℂ)*triangularEnergy x y k z := by
    rw [← es,hK₀,hK₁,hK₂]; unfold triangularEnergy exchangeSum; ring
  have hb : R*((g:ℂ) • triangularH hx hy k z)*Rᴴ =
      triangularBondSum (x:=x) (y:=y) k (J 0) (J 1) (J 2) := by
    rw [← triangular_scaled_bonds hx hy hk z (g:ℂ),← hK₀,← hK₁,← hK₂]
    have ax := Nat.le_of_dvd (NeZero.pos x) hx
    have ay := Nat.le_of_dvd (NeZero.pos y) hy
    simpa only [K,Equiv.apply_symm_apply] using
      rotate_triangular_hamiltonian (x:=x) (y:=y) (by omega) (by omega) k U K
  obtain ⟨v,hs',hv,ho,he⟩ := triangular_gap_trial_chord hx hy hk hL z hz h1
  rw [← hb,ee]
  apply (rotated_scale_trial U _ _ g _ hg (triangular_ground_energy hx hy hk z hz.le).1 hs' hv ho he).trans
  calc
    _ = (3*(g*(k*faceBound z)))*(waveStep (max x y))^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound (by norm_num)) (sq_nonneg _)

/-- A single constant works for every allowed rectangle at fixed spin and
fixed exchanges, without sorting or rescaling the physical Hamiltonian. -/
theorem triangular_physical_gap {k : ℕ} (hk : 0<k) (J : Fin 3 → ℝ) (hn : ∀ i,J i≠0)
    (hd : Function.Injective J) (hl : J 0*J 1+J 1*J 2+J 2*J 0=0) (hs : 0<J 0+J 1+J 2) :
    ∃ C : ℝ, ∀ (x y : ℕ) [NeZero x] [NeZero y], 3∣x → 3∣y → 4≤max x y →
      physicalSpinGap k (triangularBondSum (x:=x) (y:=y) k (J 0) (J 1) (J 2))
        (-(x*y:ℂ)*((k:ℂ)/2)^2*((J 0:ℂ)+J 1+J 2)) ≤ C/((max x y:ℕ):ℝ)^2 := by
  refine ⟨12*‖physicalTriangleDefect k J‖*Real.pi^2,?_⟩
  intro x y _ _ hx hy hL
  apply (triangular_physical_gap_chord hk J hn hd hl hs x y hx hy hL).trans
  calc
    _ ≤ 3*‖physicalTriangleDefect k J‖*(2*Real.pi/(max x y:ℕ))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (waveStep_le _) 2) (by positivity)
    _ = _ := by ring

end Baxter.XYZ
