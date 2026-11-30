/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZFace
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section

open Matrix
open scoped Kronecker ComplexOrder

namespace Baxter.XYZ

abbrev Word (ι : Type*) := ι → Bool
abbrev Face (ι : Type*) := Fin 3 ↪ ι
abbrev Outside {ι : Type*} (f : Face ι) := {i : ι // i ∉ Set.range f}

private def bits : (Fin 3 → Bool) ≃ Triple where
  toFun v := (v 0, v 1, v 2)
  invFun x := ![x.1, x.2.1, x.2.2]
  left_inv v := by funext j; fin_cases j <;> rfl
  right_inv _ := rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Read the three active bits in face order, retaining the spectator word. -/
def split (f : Face ι) : Word ι ≃ Triple × Word (Outside f) :=
  (Equiv.piEquivPiSubtypeProd (· ∈ Set.range f) (fun _ => Bool)).trans
    ((Equiv.arrowCongr f.toEquivRange.symm (Equiv.refl Bool) |>.trans bits).prodCongr
      (Equiv.refl _))

omit [Fintype ι] in
theorem split_apply (f : Face ι) (s : Word ι) :
    split f s = ((s (f 0),s (f 1),s (f 2)),fun i : Outside f => s i.val) := rfl

def liftFace (f : Face ι) (M : Matrix Triple Triple ℂ) : Matrix (Word ι) (Word ι) ℂ :=
  (M ⊗ₖ (1 : Matrix (Word (Outside f)) _ ℂ)).submatrix (split f) (split f)

theorem lift_shift (f : Face ι) (M : Matrix Triple Triple ℂ) (a : ℂ) :
    liftFace f (M - a • 1) = liftFace f M - a • 1 := by
  ext s t
  by_cases he : s = t
  · subst t
    simp [liftFace, Matrix.kroneckerMap_apply]
  · have hst := (split f).injective.ne he
    rcases (not_and_or.mp (mt Prod.ext_iff.mpr hst)) with h1 | h2
    · simp [liftFace, Matrix.kroneckerMap_apply, Matrix.one_apply, he, h1]
    · simp [liftFace, Matrix.kroneckerMap_apply, Matrix.one_apply, he, h2]

theorem lift_positive (f : Face ι) {M : Matrix Triple Triple ℂ} (hM : M.PosSemidef) :
    (liftFace f M).PosSemidef :=
  (hM.kronecker PosSemidef.one).submatrix _

def productVector (u : ι → Spinor) : Word ι → ℂ := fun s => ∏ i, u i (s i)

private theorem vector_split (f : Face ι) (u : ι → Spinor) (s : Word ι) :
    productVector u s =
    tensor3 (u (f 0)) (u (f 1)) (u (f 2)) (split f s).1 *
      ∏ j : Outside f, u j (s j) := by
  rw [productVector, ← Fintype.prod_subtype_mul_prod_subtype (· ∈ Set.range f)]
  congr 1
  letI : Fintype (Set.range f) := Subtype.fintype _
  calc
    _ = ∏ j : Fin 3, u (f j) (s (f j)) :=
      Fintype.prod_equiv f.toEquivRange.symm _ _ (fun j => by
        have he := congrArg Subtype.val (f.toEquivRange.apply_symm_apply j)
        change f (f.toEquivRange.symm j) = j.val at he
        rw [he])
    _ = _ := by simp [Fin.prod_univ_three, tensor3, split_apply, mul_assoc]

theorem lift_mulVec (f : Face ι) (M : Matrix Triple Triple ℂ) (v : Word ι → ℂ) (s : Word ι) :
    (liftFace f M *ᵥ v) s =
      (M *ᵥ fun j => v ((split f).symm (j,(split f s).2))) (split f s).1 := by
  classical
  rw [liftFace, submatrix_mulVec_equiv]
  simp [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite]

theorem lift_product_apply (f : Face ι) (M : Matrix Triple Triple ℂ) (u : ι → Spinor)
    (s : Word ι) :
    (liftFace f M *ᵥ productVector u) s = (∏ k : Outside f, u k (s k)) *
      (M *ᵥ tensor3 (u (f 0)) (u (f 1)) (u (f 2))) (split f s).1 := by
  rw [lift_mulVec]
  have hs : ∀ j : Triple, productVector u ((split f).symm (j,(split f s).2)) =
      (∏ k : Outside f, u k (s k)) * tensor3 (u (f 0)) (u (f 1)) (u (f 2)) j := by
    intro j
    rw [vector_split f, Equiv.apply_symm_apply]
    have ht := congrArg Prod.snd ((split f).apply_symm_apply (j,(split f s).2))
    change (fun k : Outside f => (split f).symm (j,(split f s).2) k) = (fun k : Outside f => s k.val) at ht
    simp_rw [fun k => congrFun ht k, mul_comm]
  simp_rw [hs]
  change ( _ *ᵥ ((_ : ℂ) • tensor3 _ _ _)) _ = _
  rw [mulVec_smul]
  rfl

theorem lift_product (z : ℝ) (f : Face ι) (u : ι → Spinor)
    (hp : Phase z (u (f 0)) (u (f 1)) (u (f 2))) :
    liftFace f (h z - e z • 1) *ᵥ productVector u = 0 := by
  have hrow := (product_rows z _ _ _).2 hp
  have hlocal : (h z - e z • 1) *ᵥ tensor3 (u (f 0)) (u (f 1)) (u (f 2)) = 0 := by
    rw [physical_gram, smul_mulVec, ← mulVec_mulVec, hrow, mulVec_zero, smul_zero]
  funext s
  simp [lift_product_apply,hlocal]

/-- Physical face equations for each individual choice of the spectator bits. -/
theorem lift_zero_iff_rows (z : ℝ) (f : Face ι) (v : Word ι → ℂ) :
    liftFace f (h z - e z • 1) *ᵥ v = 0 ↔
      ∀ s : Word (Outside f), (rows z) *ᵥ (fun j => v ((split f).symm (j,s))) = 0 := by
  have localKer (w : Triple → ℂ) :
      (h z - e z • 1) *ᵥ w = 0 ↔ rows z *ᵥ w = 0 := by
    rw [physical_gram, smul_mulVec, smul_eq_zero, conjTranspose_mul_self_mulVec_eq_zero]
    simp
  constructor
  · intro H s
    apply (localKer _).mp
    funext j
    have he := congrFun H ((split f).symm (j,s))
    simpa only [lift_mulVec, Equiv.apply_symm_apply, Pi.zero_apply] using he
  · intro H
    funext s
    rw [lift_mulVec]
    exact congrFun ((localKer _).mpr (H (split f s).2)) (split f s).1

variable {τ : Type*} [Fintype τ]

/-- Sum of the physical XYZ faces. Multiply by 1/2 on the triangular torus,
where every bond occurs twice. On the honeycomb line graph every bond occurs once. -/
def faceSum (z : ℝ) (faces : τ → Face ι) : Matrix (Word ι) (Word ι) ℂ :=
  ∑ t, liftFace (faces t) (h z)

theorem volume_shift (z : ℝ) (faces : τ → Face ι) :
    faceSum z faces - (Fintype.card τ * e z) • 1 =
      ∑ t, liftFace (faces t) (h z - e z • 1) := by
  simp_rw [lift_shift]
  simp [faceSum, Finset.sum_sub_distrib, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul]

theorem volume_posSemidef (z : ℝ) (faces : τ → Face ι) :
    (faceSum z faces - (Fintype.card τ * e z) • 1).PosSemidef := by
  rw [volume_shift]
  exact posSemidef_sum _ fun t _ => lift_positive _ (physical_posSemidef z)

theorem product_at_volume_energy (z : ℝ) (faces : τ → Face ι) (u : ι → Spinor)
    (hp : ∀ t, Phase z (u (faces t 0)) (u (faces t 1)) (u (faces t 2))) :
    faceSum z faces *ᵥ productVector u = (Fintype.card τ * e z) • productVector u := by
  apply sub_eq_zero.mp
  have hv := congrArg (fun M => M *ᵥ productVector u) (volume_shift z faces)
  simpa [sub_mulVec, smul_mulVec, Matrix.sum_mulVec, lift_product z _ u (hp _)] using hv

/-- In finite volume the eigenspace at the sum of the face minima is exactly
the simultaneous kernel of every shifted local Hamiltonian. -/
theorem volume_energy_iff (z : ℝ) (faces : τ → Face ι) (v : Word ι → ℂ) :
    faceSum z faces *ᵥ v = (Fintype.card τ * e z) • v ↔
      ∀ t, liftFace (faces t) (h z - e z • 1) *ᵥ v = 0 := by
  let D := fun t => liftFace (faces t) (h z - e z • 1)
  have hd (t : τ) : (D t).PosSemidef := lift_positive _ (physical_posSemidef z)
  have shift := congrArg (fun M => M *ᵥ v) (volume_shift z faces)
  change (_ - _) *ᵥ v = (∑ t, D t) *ᵥ v at shift
  rw [sub_mulVec, smul_mulVec, one_mulVec, Matrix.sum_mulVec] at shift
  rw [← sub_eq_zero, shift]
  constructor
  · intro hv t
    have ht : ∑ j, star v ⬝ᵥ ((D j) *ᵥ v) = 0 := by
      rw [← dotProduct_sum, hv, dotProduct_zero]
    exact ((hd t).dotProduct_mulVec_zero_iff v).mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => (hd j).dotProduct_mulVec_nonneg v)).mp
        ht t (Finset.mem_univ _))
  · intro hv
    simp [D, hv]

end Baxter.XYZ
