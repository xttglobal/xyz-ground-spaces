/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZVolume

noncomputable section
open Matrix
open scoped ComplexOrder
namespace Baxter.XYZ

variable {I A : Type*} [Fintype I] [Fintype A]

def oneDefect [DecidableEq I] (u b : I → Spinor) (i : I) : Word I → ℂ :=
  productVector (Function.update u i (b i))

theorem product_inner [DecidableEq I] (u v : I → Spinor) :
    star (productVector u) ⬝ᵥ productVector v = ∏ i, star (u i) ⬝ᵥ v i := by
  classical
  simp only [dotProduct,productVector,Pi.star_apply,star_prod, ← Finset.prod_mul_distrib,
    Fintype.prod_sum]

theorem oneDefect_orthogonal [DecidableEq I] (u b : I → Spinor)
    (horth : ∀ i, star (b i) ⬝ᵥ u i = 0) (i j : I) (hij : i ≠ j) :
    star (oneDefect u b i) ⬝ᵥ oneDefect u b j = 0 := by
  unfold oneDefect
  rw [product_inner]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simpa [Function.update_of_ne hij] using horth i

theorem productVector_ne_zero (u : I → Spinor) (hu : ∀ i, u i ≠ 0) :
    productVector u ≠ 0 := by
  classical
  have h (i : I) : ∃ b, u i b ≠ 0 := by
    by_contra! he
    exact hu i (funext he)
  choose s hs using h
  intro he
  exact (Finset.prod_ne_zero_iff.mpr (fun i _ => hs i)) (congrFun he s)

theorem oneDefect_ne_zero [DecidableEq I] (u b : I → Spinor)
    (hu : ∀ i, u i ≠ 0) (hb : ∀ i, b i ≠ 0) (i : I) :
    oneDefect u b i ≠ 0 := by
  apply productVector_ne_zero
  intro j
  by_cases h : j=i
  · simpa [h] using hb i
  · simpa [Function.update_of_ne h] using hu j

def trialVector (w : I → (A → ℂ)) (f : I → ℂ) : A → ℂ := ∑ i, f i • w i

theorem trial_inner (w : I → (A → ℂ)) (ho : ∀ i j, i ≠ j → star (w i) ⬝ᵥ w j=0) (f : I → ℂ) :
    star (trialVector w f) ⬝ᵥ trialVector w f =
      ∑ i, (Complex.normSq (f i) : ℂ) * (star (w i) ⬝ᵥ w i) := by
  classical
  simp only [trialVector,star_sum,star_smul,sum_dotProduct,dotProduct_sum,
    dotProduct_smul,smul_dotProduct,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [Complex.normSq_eq_conj_mul_self]
    change _ = star (f i) * f i * (star (w i) ⬝ᵥ w i)
    ring
  · intro j _ hji
    simp [ho j i hji]
  · simp

/-- Changing a vector by an element of a Hermitian matrix's kernel preserves
the value of its quadratic form. -/
theorem form_replace {M : Matrix A A ℂ} (hM : M.IsHermitian) (u v : A → ℂ)
    (he : M *ᵥ u = M *ᵥ v) :
    star u ⬝ᵥ (M *ᵥ u) = star v ⬝ᵥ (M *ᵥ v) := by
  have adj (a b : A → ℂ) : star a ⬝ᵥ (M *ᵥ b) = star (M *ᵥ a) ⬝ᵥ b := by
    rw [star_mulVec,hM.eq,dotProduct_mulVec]
  rw [he,adj,he,← adj]

theorem trial_mass_pos [Nonempty I] (w : I → (A → ℂ))
    (ho : ∀ i j, i ≠ j → star (w i) ⬝ᵥ w j=0) (hw : ∀ i, w i≠0)
    (f : I → ℂ) (hf : ∀ i, f i≠0) :
    0 < (star (trialVector w f) ⬝ᵥ trialVector w f).re := by
  rw [trial_inner w ho]
  simp only [Complex.re_sum,Complex.re_ofReal_mul]
  apply Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  exact mul_pos (Complex.normSq_pos.mpr (hf i)) (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr (hw i))).1

end Baxter.XYZ
