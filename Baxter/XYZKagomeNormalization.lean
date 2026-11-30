/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZMatchingWeight
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.LinearAlgebra.Isomorphisms

noncomputable section
open scoped Classical
namespace Baxter.XYZ.Collision

/-- Branches and square-free monomials in the independent cycle signs. -/
abbrev Mask (n : ℕ) := Fin n → Bool

abbrev Disc := PowerSeries ℂ

def support {n : ℕ} (a : Mask n) : Finset (Fin n) := Finset.univ.filter fun i => a i = true

private def entry (a b : Bool) : ℂ := if a && b then -1 else 1

def character {n : ℕ} (a b : Mask n) : ℂ := ∏ i, entry (a i) (b i)

theorem orthogonal {n : ℕ} (a b : Mask n) :
    ∑ e : Mask n, character a e * character e b = if a = b then (2:ℂ)^n else 0 := by
  have one (i : Fin n) : ∑ e : Bool, entry (a i) e * entry e (b i) =
      if a i = b i then 2 else 0 := by
    cases ha : a i <;> cases hb : b i <;> norm_num [entry, Fintype.sum_bool, ha, hb]
  simp only [character, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin n) (e : Bool) => entry (a i) e * entry e (b i)), Finset.prod_congr rfl (fun i _ => one i)]
  by_cases h : a = b
  · subst b
    simp
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Evaluate in the sign-character basis, with a disc coefficient per monomial. -/
def fourier (n : ℕ) : (Mask n → Disc) →ₗ[ℂ] (Mask n → Disc) where
  toFun f e := ∑ a, character e a • f a
  map_add' f g := by ext e : 1; simp [Finset.sum_add_distrib]
  map_smul' r f := by ext e : 1; simp [Finset.smul_sum, smul_comm r]

theorem fourier_twice (n : ℕ) (f : Mask n → Disc) (e : Mask n) :
    fourier n (fourier n f) e = (2^n : ℂ) • f e := by
  simp only [fourier, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, orthogonal]
  simp

/-- Inverse Fourier transform, acting on formal series on the branches. -/
def coefficients (n : ℕ) : (Mask n → Disc) →ₗ[ℂ] (Mask n → Disc) := ((2:ℂ)^n)⁻¹ • fourier n

@[simp] theorem coefficients_fourier (n : ℕ) (f : Mask n → Disc) :
    coefficients n (fourier n f) = f := by
  ext a : 1
  simp [coefficients, fourier_twice, smul_smul]

@[simp] theorem fourier_coefficients (n : ℕ) (f : Mask n → Disc) :
    fourier n (coefficients n f) = f := by
  change fourier n (((2:ℂ)^n)⁻¹ • fourier n f) = f
  rw [map_smul]
  ext a : 1
  simp [fourier_twice,smul_smul]

/-- On each branch the generator for cycle i evaluates to its sign times the common
parameter. Thus the monomial of support a is its sign character times X to |a|. -/
def restrictMonomials (n : ℕ) : (Mask n → Disc) →ₗ[ℂ] (Mask n → Disc) :=
  (fourier n).comp (show (Mask n → Disc) →ₗ[ℂ] (Mask n → Disc) from
    { toFun := fun f a => PowerSeries.X^(support a).card * f a
      map_add' := fun f g => by ext a : 1; simp [mul_add]
      map_smul' := fun r f => by ext a : 1; simp })

theorem restrict_injective (n : ℕ) : Function.Injective (restrictMonomials n) := by
  intro f g h
  have h' := congrArg (coefficients n) h
  simp only [restrictMonomials,LinearMap.comp_apply,coefficients_fourier] at h'
  funext a
  exact mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) (congrFun h' a)

abbrev Jet (n : ℕ) := (a : Mask n) → Fin (support a).card → ℂ

/-- Coefficients of degree strictly below the support size measure failure to glue. -/
def discrepancy (n : ℕ) : (Mask n → Disc) →ₗ[ℂ] Jet n where
  toFun f a i := PowerSeries.coeff i.val (coefficients n f a)
  map_add' f g := by ext a i; simp
  map_smul' r f := by ext a i; simp

theorem discrepancy_surjective (n : ℕ) : Function.Surjective (discrepancy n) := by
  intro jets
  let lift (a : Mask n) : Disc := PowerSeries.mk fun i => if h : i < (support a).card then jets a ⟨i,h⟩ else 0
  refine ⟨fourier n lift,?_⟩
  funext a i
  simp [discrepancy,lift,i.isLt]

theorem ker_discrepancy (n : ℕ) : LinearMap.ker (discrepancy n) = LinearMap.range (restrictMonomials n) := by
  ext f
  constructor
  · intro hf
    have hd (a : Mask n) : PowerSeries.X ^ (support a).card ∣ coefficients n f a := by
      apply PowerSeries.X_pow_dvd_iff.mpr
      intro i hi
      exact congrFun (congrFun (LinearMap.mem_ker.mp hf) a) ⟨i,hi⟩
    choose g hg using hd
    refine ⟨g,?_⟩
    rw [← fourier_coefficients n f]
    apply congrArg (fourier n)
    exact funext fun a => (hg a).symm
  · rintro ⟨g,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext a i
    change PowerSeries.coeff i.val (coefficients n (restrictMonomials n g) a) = 0
    simp only [restrictMonomials, LinearMap.comp_apply, coefficients_fourier]
    exact PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right _ _) i.val i.isLt

/-- The quotient of the branch rings by the square-free monomial restrictions,
with its individual low-order jet conditions retained. -/
def quotientEquiv (n : ℕ) :
    ((Mask n → Disc) ⧸ LinearMap.range (restrictMonomials n)) ≃ₗ[ℂ] Jet n :=
  (Submodule.quotEquivOfEq _ _ (ker_discrepancy n).symm).trans
    ((discrepancy n).quotKerEquivOfSurjective (discrepancy_surjective n))

private def flip (n : ℕ) : Equiv.Perm (Mask n) where
  toFun a i := !(a i)
  invFun a i := !(a i)
  left_inv a := by funext i; simp
  right_inv a := by funext i; simp

/-- Counting the missing Taylor coefficients in complementary pairs gives the
delta invariant, including the smooth case with no independent signs. -/
theorem twice_quotient_dimension (n : ℕ) :
    2 * Module.finrank ℂ ((Mask n → Disc) ⧸ LinearMap.range (restrictMonomials n)) = n * 2^n := by
  have count (a : Mask n) : (support a).card + (support (flip n a)).card = n := by
    simpa [support,flip] using
      (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => a i = true))
  rw [(quotientEquiv n).finrank_eq]
  change 2 * Module.finrank ℂ ((a : Mask n) → Fin (support a).card → ℂ) = _
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_pi, Fintype.card_fin, two_mul]
  calc
    _ = (∑ a : Mask n, (support a).card) + ∑ a : Mask n, (support (flip n a)).card := by
      rw [Equiv.sum_comp (flip n) (fun a => (support a).card)]
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      simp [count,Mask, Nat.mul_comm]

end Baxter.XYZ.Collision
