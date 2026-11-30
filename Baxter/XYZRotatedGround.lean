/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZLatticeRotation

noncomputable section
open Matrix
open scoped ComplexOrder
namespace Baxter.XYZ

private def permuteConstituents {I : Type*} {k : ℕ} (π : I → Equiv.Perm (Fin k)) :
    Equiv.Perm (Word (I × Fin k)) where
  toFun s i := s (i.1,π i.1 i.2)
  invFun s i := s (i.1,(π i.1).symm i.2)
  left_inv s := by funext i; simp
  right_inv s := by funext i; simp

theorem tensor_rotates_onsite {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}
    (A : Matrix Bool Bool ℂ) {v : Word (I × Fin k) → ℂ} (hv : OnsiteSymmetric v) :
    OnsiteSymmetric (siteTensor (fun _ : I × Fin k => A) *ᵥ v) := by
  classical
  intro π s
  let τ := permuteConstituents π
  let M := siteTensor (fun _ : I × Fin k => A)
  have hM (s t) : M (τ s) (τ t)=M s t := by
    change (∏ i : I × Fin k, A (s (i.1,π i.1 i.2)) (t (i.1,π i.1 i.2))) = ∏ i, A (s i) (t i)
    simp only [Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ => Equiv.prod_comp (π i) (fun j => A (s (i,j)) (t (i,j)))
  change (∑ t, M (τ s) t*v t)=∑ t, M s t*v t
  calc
    _ = ∑ t, M (τ s) (τ t)*v (τ t) := (Equiv.sum_comp τ _).symm
    _ = _ := Finset.sum_congr rfl fun t _ => congrArg₂ (·*·) (hM s t) (hv π t)

theorem shift_rotation {V : Type*} [Fintype V] [DecidableEq V]
    (H R : Matrix V V ℂ) (E : ℂ) (hR : R*Rᴴ=1) :
    (R*H*Rᴴ)-E • 1=R*(H-E • 1)*Rᴴ := by
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,mul_one,Matrix.smul_mul,hR]

/-- Under an axis unitary, both on-site symmetry and the entire physical eigenspace
are transported by the tensor product of the one-spin unitary. -/
theorem rotated_ground_map {I : Type*} [Fintype I] [DecidableEq I] (k : ℕ)
    {π : Equiv.Perm (Fin 3)} (U : SpinAxisChange π)
    (H : Matrix (Word (I × Fin k)) (Word (I × Fin k)) ℂ) (E : ℂ) :
    let R := spinRotation U (I × Fin k)
    symmetricSpace I k ⊓ energySpace (R*H*Rᴴ) E =
      (symmetricSpace I k ⊓ energySpace H E).map R.mulVecLin := by
  let R := spinRotation U (I × Fin k)
  obtain ⟨hu,hu'⟩ := spinRotation_unitary (I:=I × Fin k) U
  change Rᴴ*R=1 at hu
  change R*Rᴴ=1 at hu'
  ext v
  change (_ ∧ _) ↔ ∃ w, (_ ∧ _) ∧ R *ᵥ w=v
  constructor
  · rintro ⟨hs,he⟩
    have hback : R *ᵥ (Rᴴ *ᵥ v)=v := by rw [mulVec_mulVec,hu',one_mulVec]
    refine ⟨Rᴴ *ᵥ v,⟨?_,?_⟩,hback⟩
    · change OnsiteSymmetric ((siteTensor (fun _ : I × Fin k => U.matrix))ᴴ *ᵥ v)
      rw [tensor_conjTranspose]
      exact tensor_rotates_onsite _ hs
    · change v ∈ energySpace (R*H*Rᴴ) E at he
      change (Rᴴ *ᵥ v) ∈ energySpace H E
      rw [mem_energySpace] at he ⊢
      have eq := congrArg (Rᴴ *ᵥ ·) he
      rw [mulVec_mulVec,mulVec_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,one_mul] at eq
      exact (mulVec_mulVec _ _ _).trans eq
  · rintro ⟨w,⟨hs,he⟩,rfl⟩
    refine ⟨tensor_rotates_onsite _ hs,?_⟩
    change w ∈ energySpace H E at he
    change (R *ᵥ w) ∈ energySpace (R*H*Rᴴ) E
    rw [mem_energySpace] at he ⊢
    rw [mulVec_mulVec,Matrix.mul_assoc,hu,mul_one,← mulVec_mulVec,he,mulVec_smul]

/-- Ground energy, phase span, and full dimension in the original physical axes. -/
theorem triangular_physical_axes {x y k : ℕ} [NeZero x] [NeZero y]
    (hx : 3∣x) (hy : 3∣y) (hk : 0<k) (J : Fin 3 → ℝ) (hn : ∀ i,J i≠0)
    (hd : Function.Injective J) (hl : J 0*J 1+J 1*J 2+J 2*J 0=0) (hs : 0<J 0+J 1+J 2) :
    let H := triangularBondSum (x:=x) (y:=y) k (J 0) (J 1) (J 2)
    let E : ℂ := -(x*y:ℂ)*((k:ℂ)/2)^2*((J 0:ℂ)+J 1+J 2)
    (H-E • 1).PosSemidef ∧ Module.finrank ℂ ↥(symmetricSpace (Cell x y) k ⊓ energySpace H E)=2*k*(x*y) ∧
    ∃ (π : Equiv.Perm (Fin 3)) (U : SpinAxisChange π) (g z : ℝ), 0<g ∧ 0<z ∧ z<1 ∧
      J (π 0)=g*(1+z) ∧ J (π 1)=g*(1-z) ∧ J (π 2)=g*((z^2-1)/2) ∧
      symmetricSpace (Cell x y) k ⊓ energySpace H E =
        (triangularPhaseSpan hx hy k z).map (spinRotation U (Cell x y × Fin k)).mulVecLin := by
  obtain ⟨π,g,z,hg,hz,h1,hx',hy',hz'⟩ := physical_exchange_parameters J hn hd hl hs
  obtain ⟨U⟩ := spinAxisChange_nonempty π
  let K (i : Fin 3) : ℂ := J (π i)
  let B := triangularBondSum (x:=x) (y:=y) k (K 0) (K 1) (K 2)
  let R := spinRotation U (Cell x y × Fin k)
  let E : ℂ := -(x*y:ℂ)*((k:ℂ)/2)^2*((J 0:ℂ)+J 1+J 2)
  have e : K 0+K 1+K 2 = (J 0:ℂ)+J 1+J 2 := by
    simpa only [K,Fin.sum_univ_three,add_assoc] using Equiv.sum_comp π (fun i => (J i:ℂ))
  have HH := triangular_original_units hx hy hk g z hg hz h1
  dsimp only at HH
  have e₀ : K 0=(g:ℂ)*(1+(z:ℂ)) := by dsimp only [K]; exact_mod_cast hx'
  have e₁ : K 1=(g:ℂ)*(1-(z:ℂ)) := by dsimp only [K]; exact_mod_cast hy'
  have e₂ : K 2=(g:ℂ)*(((z:ℂ)^2-1)/2) := by dsimp only [K]; exact_mod_cast hz'
  rw [← e₀,← e₁,← e₂,e] at HH
  have hb : R*B*Rᴴ=triangularBondSum (x:=x) (y:=y) k (J 0) (J 1) (J 2) := by
    have ax := Nat.le_of_dvd (NeZero.pos x) hx
    have ay := Nat.le_of_dvd (NeZero.pos y) hy
    simpa only [K,Equiv.apply_symm_apply] using
      rotate_triangular_hamiltonian (x:=x) (y:=y) (by omega) (by omega) k U K
  obtain ⟨hu,hu'⟩ := spinRotation_unitary (I:=Cell x y × Fin k) U
  let T := Matrix.toLin'OfInv hu hu'
  dsimp only
  rw [← hb,rotated_ground_map k U B E]
  refine ⟨?_,?_,π,U,g,z,hg,hz,h1,hx',hy',hz',congrArg (Submodule.map R.mulVecLin) HH.2.1⟩
  · rw [shift_rotation _ _ E hu']
    exact HH.1.mul_mul_conjTranspose_same _
  · exact (LinearEquiv.finrank_map_eq T _).trans HH.2.2

/-- The same-colour correlation operator is scalar on every original-axis
ground vector, for every pair of distinct equal-colour spin sites. -/
theorem triangular_physical_correlation {x y k : ℕ} [NeZero x] [NeZero y]
    (hx : 3∣x) (hy : 3∣y) (hk : 0<k) (J : Fin 3 → ℝ) (hn : ∀ i,J i≠0)
    (hd : Function.Injective J) (hl : J 0*J 1+J 1*J 2+J 2*J 0=0) (hs : 0<J 0+J 1+J 2)
    {ψ : Word (Cell x y × Fin k) → ℂ}
    (hψ : ψ ∈ symmetricSpace (Cell x y) k ⊓ energySpace
      (triangularBondSum k (J 0) (J 1) (J 2)) (-(x*y:ℂ)*((k:ℂ)/2)^2*((J 0:ℂ)+J 1+J 2)))
    (u v : Cell x y) (huv : u≠v) (hc : triColour hx hy u=triColour hx hy v) :
    spinBond 1 1 1 k u v *ᵥ ψ=((k:ℂ)/2)^2 • ψ := by
  obtain ⟨_,_,π,U,g,z,_,hz,h1,_,_,_,hspace⟩ := triangular_physical_axes hx hy hk J hn hd hl hs
  rw [hspace] at hψ
  obtain ⟨w,hw,rfl⟩ := hψ
  let R := spinRotation U (Cell x y × Fin k)
  let B := spinBond 1 1 1 k u v
  have rot : R*B*Rᴴ=B := by
    simp only [B,spinBond,Matrix.mul_sum,Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact rotate_bond U (fun _ => 1) (u,i) (v,j) (fun h => huv (congrArg Prod.fst h))
  have right : Rᴴ*R=1 := (spinRotation_unitary U).1
  have commute : B*R=R*B := by
    calc
      _ = (R*B*Rᴴ)*R := congrArg (·*R) rot.symm
      _ = _ := by rw [Matrix.mul_assoc,right,mul_one]
  have corr := triangular_same_colour_dot hx hy hk z hz h1
    (triangular_span_le_ground hx hy hk z hw) u v huv hc
  change B *ᵥ (R *ᵥ w)=_ • (R *ᵥ w)
  rw [mulVec_mulVec,commute,← mulVec_mulVec,corr,mulVec_smul]

end Baxter.XYZ
