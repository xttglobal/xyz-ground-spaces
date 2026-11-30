/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZSingleTriangle
import Baxter.XYZRotatedGround
import Mathlib.Analysis.CStarAlgebra.Matrix

noncomputable section
open Matrix WithLp
open scoped InnerProductSpace ComplexOrder
namespace Baxter.XYZ

def physicalTriangleSpace (k : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (Word (Fin 3 × Fin k))) :=
  (symmetricSpace (Fin 3) k).comap (WithLp.linearEquiv 2 ℂ _).toLinearMap

def singleTriangleBondSum (k : ℕ) (J : Fin 3 → ℂ) :=
  let B := spinBond (A:=Fin 3) (J 0) (J 1) (J 2) k
  B 0 1+B 1 2+B 2 0

def singleTriangleEnergy (k : ℕ) (J : Fin 3 → ℂ) :=
  -((k:ℂ)/2)^2*(J 0+J 1+J 2)

private theorem permuted_bond_entry {A : Type*} (p : Equiv.Perm A) (a b : A)
    (X Y Z : ℂ) (s t : Word A) :
    bondAt X Y Z a b (s ∘ p) (t ∘ p)=bondAt X Y Z (p a) (p b) s t := by
  classical
  have iff : agreeOff a b (s ∘ p) (t ∘ p) ↔ agreeOff (p a) (p b) s t := by
    constructor
    · intro h i
      obtain ⟨i,rfl⟩ := p.surjective i
      exact fun ha hb => h i (fun he => ha (congrArg p he)) (fun he => hb (congrArg p he))
    · exact fun h i ha hb => h (p i) (p.injective.ne ha) (p.injective.ne hb)
  simp only [bondAt,iff,Function.comp_apply]

private theorem spinBond_preserves_onsite {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}
    (X Y Z : ℂ) (a b : I) {v : Word (I × Fin k) → ℂ} (hv : OnsiteSymmetric v) :
    OnsiteSymmetric (spinBond X Y Z k a b *ᵥ v) := by
  intro π s
  let p := Equiv.prodCongrRight π
  let q := Equiv.arrowCongr p.symm (Equiv.refl Bool)
  let M := spinBond X Y Z k a b
  have ent (t : Word (I × Fin k)) : M (s ∘ p) (t ∘ p)=M s t := by
    simp only [M,spinBond,Matrix.sum_apply,permuted_bond_entry]
    change (∑ i,∑ j,bondAt X Y Z (a,π a i) (b,π b j) s t)=_
    calc
      _ = ∑ i,∑ j, bondAt X Y Z (a,π a i) (b,j) s t :=
        Finset.sum_congr rfl fun i _ => Equiv.sum_comp (π b) (fun j => bondAt X Y Z (a,π a i) (b,j) s t)
      _ = _ := Equiv.sum_comp (π a) (fun i => ∑ j,bondAt X Y Z (a,i) (b,j) s t)
  change (∑ t,M (s ∘ p) t*v t)=∑ t,M s t*v t
  rw [← Equiv.sum_comp q (fun t => M (s ∘ p) t*v t)]
  exact Finset.sum_congr rfl fun t _ => congrArg₂ (·*·) (ent t) (hv π t)

private theorem single_triangle_preserves_onsite {k : ℕ} (J : Fin 3 → ℂ)
    {v : Word (Fin 3 × Fin k) → ℂ} (hv : OnsiteSymmetric v) :
    OnsiteSymmetric ((singleTriangleBondSum k J-singleTriangleEnergy k J • 1) *ᵥ v) := by
  change _ ∈ symmetricSpace (Fin 3) k
  simp only [sub_mulVec,singleTriangleBondSum,add_mulVec,smul_mulVec,one_mulVec]
  exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (spinBond_preserves_onsite _ _ _ _ _ hv) (spinBond_preserves_onsite _ _ _ _ _ hv))
    (spinBond_preserves_onsite _ _ _ _ _ hv)) (Submodule.smul_mem _ _ hv)

/-- The shifted three-bond Hamiltonian on the tensor product of the three
physical spin-k/2 spaces, using the inherited Hilbert norm. -/
def physicalTriangleDefect (k : ℕ) (J : Fin 3 → ℝ) :
    physicalTriangleSpace k →L[ℂ] physicalTriangleSpace k :=
  let K := fun i => (J i:ℂ)
  let H := singleTriangleBondSum k K-singleTriangleEnergy k K • 1
  ((Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=Word (Fin 3 × Fin k)) H).comp
    (physicalTriangleSpace k).subtypeL).codRestrict
    (physicalTriangleSpace k) (fun v => single_triangle_preserves_onsite K v.2)

private theorem physical_triangle_form_le {k : ℕ} (J : Fin 3 → ℝ)
    {v : Word (Fin 3 × Fin k) → ℂ} (hs : OnsiteSymmetric v) :
    let K := fun i => (J i:ℂ)
    (star v ⬝ᵥ ((singleTriangleBondSum k K-singleTriangleEnergy k K • 1) *ᵥ v)).re ≤
      ‖physicalTriangleDefect k J‖*(star v ⬝ᵥ v).re := by
  let a : physicalTriangleSpace k := ⟨toLp 2 v,hs⟩
  let D := physicalTriangleDefect k J
  have h := (re_inner_le_norm (𝕜:=ℂ) a (D a)).trans
    (mul_le_mul_of_nonneg_left (D.le_opNorm a) (norm_nonneg a))
  rw [Submodule.coe_inner,EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] at h
  rw [show ‖a‖*(‖D‖*‖a‖)=‖D‖*‖a‖^2 by ring,
    show ‖a‖^2=(star v ⬝ᵥ v).re from (norm_sq_eq_re_inner (𝕜:=ℂ) (toLp 2 v)).trans
      (congrArg Complex.re (dotProduct_comm _ _))] at h
  exact h

theorem rotated_triangle_witness_bound {k : ℕ} (hk : 0<k) (J : Fin 3 → ℝ)
    {π : Equiv.Perm (Fin 3)} (U : SpinAxisChange π) {g z : ℝ} (hg : 0<g)
    (j0 : J (π 0)=g*(1+z)) (j1 : J (π 1)=g*(1-z)) (j2 : J (π 2)=g*((z^2-1)/2))
    {v : Word (Fin 3 × Fin k) → ℂ} (hs : OnsiteSymmetric v) (hv : v≠0) {c : ℝ}
    (he : c*(star v ⬝ᵥ v).re ≤
      (star v ⬝ᵥ ((singleTriangleH k z-((k:ℂ)^2*e z) • 1) *ᵥ v)).re) :
    g*c ≤ ‖physicalTriangleDefect k J‖ := by
  let R := spinRotation U (Fin 3 × Fin k)
  let K (i : Fin 3) : ℂ := J (π i)
  let P (i : Fin 3) : ℂ := J i
  let A := singleTriangleH k z
  let E := (k:ℂ)^2*e z
  have h0 : K 0=(g:ℂ)*(1+(z:ℂ)) := by dsimp only [K]; exact_mod_cast j0
  have h1 : K 1=(g:ℂ)*(1-(z:ℂ)) := by dsimp only [K]; exact_mod_cast j1
  have h2 : K 2=(g:ℂ)*(((z:ℂ)^2-1)/2) := by dsimp only [K]; exact_mod_cast j2
  have es : K 0+K 1+K 2=P 0+P 1+P 2 := by
    simpa only [K,P,Fin.sum_univ_three,add_assoc] using Equiv.sum_comp π P
  have ee : singleTriangleEnergy k P=(g:ℂ)*E := by
    rw [singleTriangleEnergy,← es,h0,h1,h2]
    dsimp only [E,e,XYZTriangle.energy]; ring
  have sc : singleTriangleBondSum k K=(g:ℂ) • A := by
    dsimp only [singleTriangleBondSum,A]
    rw [singleTriangle_bonds k hk]
    simp only [h0,h1,h2,spinBond,scale_bond,Finset.smul_sum,smul_add]
  have hb : R*((g:ℂ) • A)*Rᴴ=singleTriangleBondSum k P := by
    rw [← sc]
    simp only [singleTriangleBondSum,Matrix.mul_add,Matrix.add_mul,R]
    rw [rotate_spinBond (A:=Fin 3) U K k 0 1 (by decide),
      rotate_spinBond (A:=Fin 3) U K k 1 2 (by decide),
      rotate_spinBond (A:=Fin 3) U K k 2 0 (by decide)]
    simp only [K,P,Equiv.apply_symm_apply]
  obtain ⟨hu,hu'⟩ := spinRotation_unitary (I:=Fin 3 × Fin k) U
  change Rᴴ*R=1 at hu
  change R*Rᴴ=1 at hu'
  have ud (a b : Word (Fin 3 × Fin k) → ℂ) :
      star (R *ᵥ a) ⬝ᵥ (R *ᵥ b)=star a ⬝ᵥ b := by
    rw [star_mulVec,dotProduct_mulVec,vecMul_vecMul,hu,vecMul_one]
  have hphys := physical_triangle_form_le J (tensor_rotates_onsite U.matrix hs)
  change (star (R *ᵥ v) ⬝ᵥ ((singleTriangleBondSum k P-singleTriangleEnergy k P • 1) *ᵥ
    (R *ᵥ v))).re ≤ ‖physicalTriangleDefect k J‖*(star (R *ᵥ v) ⬝ᵥ (R *ᵥ v)).re at hphys
  rw [← hb,ee,shift_rotation _ _ _ hu',←smul_smul,←smul_sub,Matrix.mul_smul,
    Matrix.smul_mul,smul_mulVec,mulVec_mulVec,Matrix.mul_assoc,hu,mul_one,
    ←mulVec_mulVec,dotProduct_smul,ud,ud,smul_eq_mul,Complex.re_ofReal_mul] at hphys
  have hn := (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hv)).1
  apply (le_of_mul_le_mul_right · hn)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left he hg.le).trans hphys

end Baxter.XYZ
