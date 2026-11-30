/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeNormalization
import Mathlib.Algebra.MvPolynomial.CommRing

noncomputable section
open scoped Classical
namespace Baxter.XYZ.Collision

abbrev Poly := MvPolynomial (Fin 3) ℂ

def Bounded (m : ℕ) (p : Poly) := ∀ i, p.degreeOf i ≤ m

def expansion (v : Fin 3 → Disc) : Poly →ₐ[ℂ] Disc := MvPolynomial.aeval v

private theorem bound_add {m : ℕ} {p q : Poly} (hp : Bounded m p) (hq : Bounded m q) :
    Bounded m (p+q) := fun i => (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le (hp i) (hq i))

private theorem bound_sum {α : Type*} {m : ℕ} (s : Finset α) (p : α → Poly)
    (hb : ∀ j, Bounded m (p j)) : Bounded m (∑ j ∈ s, p j) := by
  induction s using Finset.induction_on with
  | empty => intro i; simp
  | insert j s hj ih => rw [Finset.sum_insert hj]; exact bound_add (hb j) ih

def difference (i j : Fin 3) : Poly := MvPolynomial.X i - MvPolynomial.X j

def vandermonde : Poly := difference 0 1 * difference 1 2 * difference 2 0

theorem diff_degree (i j k : Fin 3) :
    (difference i j).degreeOf k ≤ if k=i ∨ k=j then 1 else 0 := by
  apply (MvPolynomial.degreeOf_sub_le _ _ _).trans
  by_cases h : k = i <;> by_cases h' : k = j <;> simp [MvPolynomial.degreeOf_X,h,h',eq_comm] <;> split <;> decide

theorem vandermonde_bound : Bounded 2 vandermonde := by
  intro k
  apply (MvPolynomial.degreeOf_mul_le _ _ _).trans
  apply (add_le_add (MvPolynomial.degreeOf_mul_le _ _ _) (diff_degree 2 0 k)).trans
  apply (add_le_add_left (add_le_add (diff_degree 0 1 k) (diff_degree 1 2 k)) _).trans
  fin_cases k <;> decide

/-- Prescribe arbitrary finite jets at a collection of marked formal arcs by
successively correcting one Taylor coefficient using powers of a simple divisor. -/
theorem polynomial_jet_interpolation {α : Type*} [Fintype α]
    (v : α → Fin 3 → Disc) (selector : α → Poly)
    (hb : ∀ p, Bounded 4 (selector p))
    (hs : ∀ p q, PowerSeries.constantCoeff (expansion (v q) (selector p)) = if p=q then 1 else 0)
    (u : α → Disc) (hu : ∀ p, PowerSeries.constantCoeff (u p) ≠ 0)
    (hd : ∀ p, expansion (v p) vandermonde = PowerSeries.X * u p)
    (r : ℕ) (jets : α → ℕ → ℂ) :
    ∃ f : Poly, Bounded (2*r+2) f ∧ ∀ p i, i < r →
      PowerSeries.coeff i (expansion (v p) f) = jets p i := by
  classical
  induction r with
  | zero => exact ⟨0,fun i => by simp,by simp⟩
  | succ r ih =>
    obtain ⟨f,hf,hev⟩ := ih
    let c (p : α) := (jets p r - PowerSeries.coeff r (expansion (v p) f)) /
      (PowerSeries.constantCoeff (u p))^r
    let g : Poly := ∑ p, MvPolynomial.C (c p) * selector p
    have hg : Bounded 4 g := bound_sum _ _ fun p i => by
      simpa using (MvPolynomial.degreeOf_mul_le i (MvPolynomial.C (c p)) (selector p)).trans
        (add_le_add (le_refl _) (hb p i))
    have hval (q : α) : PowerSeries.constantCoeff (expansion (v q) g) = c q := by
      have hc (p : α) : PowerSeries.constantCoeff (expansion (v q) (MvPolynomial.C (c p))) = c p := by
        simp [expansion]
      simp only [g,map_sum,map_mul,hs,hc]
      simp
    refine ⟨f+vandermonde^r*g,bound_add (fun i => (hf i).trans (by omega)) (fun i => ?_),?_⟩
    · have h1 := MvPolynomial.degreeOf_pow_le i vandermonde r
      have h2 := vandermonde_bound i
      have h3 := MvPolynomial.degreeOf_mul_le i (vandermonde^r) g
      have h4 := hg i
      exact h3.trans (by nlinarith [Nat.mul_le_mul_left r h2])
    · intro q i hi
      rw [map_add,map_mul,map_pow, hd,mul_pow,mul_assoc, map_add]
      have hn (i) (hi : i < r) : PowerSeries.coeff i
          (PowerSeries.X^r*((u q)^r*expansion (v q) g)) = 0 :=
        PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right _ _) i hi
      by_cases hi' : i < r
      · rw [hn i hi',add_zero,hev q i hi']
      · have hi'' : i = r := by omega
        subst i
        rw [PowerSeries.coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self]
        simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,map_pow,hval]
        dsimp [c]
        field_simp [hu q]
        ring

end Baxter.XYZ.Collision
