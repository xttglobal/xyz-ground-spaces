/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourPrimitiveSector
import Baxter.XYZColourCrystal

noncomputable section
open Matrix
namespace Baxter.XYZ.Honeycomb

/-- The deformed row transfer restricted to the population sector. -/
def crystalPopulation (x : ℕ) [NeZero x] (p : CarryColour → ℕ) (s : ℝ) :
    Matrix (PopulationRows x p) (PopulationRows x p) ℝ :=
  (crystalTransfer x s).submatrix Subtype.val Subtype.val

private theorem weighted_pos {A : Type*} [Fintype A] [DecidableEq A] (K : Matrix A A ℕ) (T : Matrix A A ℝ)
    (nn : ∀ i j,0≤T i j) (pos : ∀ i j,0<K i j → 0<T i j) (n : ℕ) (i j : A)
    (h : 0<(K^n) i j) : 0<(T^n) i j := by
  classical
  have allnn (m : ℕ) (u v : A) : 0≤(T^m) u v := by
    induction m generalizing u with
    | zero => simp [Matrix.one_apply]; split_ifs <;> norm_num
    | succ m ih =>
      rw [pow_succ',Matrix.mul_apply]
      exact Finset.sum_nonneg (fun t _ => mul_nonneg (nn _ _) (ih t))
  induction n generalizing i with
  | zero =>
    by_cases e : i=j
    · subst j; simp
    · simp [e] at h
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply] at h ⊢
    obtain ⟨t,ht⟩ : ∃ t,0<K i t*(K^n) t j := by
      by_contra! bad
      have eq := Finset.sum_eq_zero (s:=Finset.univ) (fun t _ => Nat.eq_zero_of_le_zero (bad t))
      omega
    have h₁ : 0<K i t := Nat.pos_of_ne_zero (fun e => by simp [e] at ht)
    have h₂ : 0<(K^n) t j := Nat.pos_of_ne_zero (fun e => by simp [e] at ht)
    exact (mul_pos (pos _ _ h₁) (ih t h₂)).trans_le
      (Finset.single_le_sum (fun t _ => mul_nonneg (nn i t) (allnn n t j)) (Finset.mem_univ t))

/-- For every positive deformation up to the unweighted transfer the
support of every power contains that of the physical count. Therefore
each full-colour population sector of the deformed transfer is primitive. -/
theorem crystal_population_primitive (x : ℕ) [NeZero x] (p : CarryColour → ℕ) (hp : ∀ a,0<p a)
    {s : ℝ} (hs : 0<s) (h1 : s≤1) :
    ∃ N,0<N ∧ ∀ v w : PopulationRows x p,0<(crystalPopulation x p s^N) v w := by
  obtain ⟨N,hN,h⟩ := full_population_primitive x p hp
  refine ⟨N,hN,fun v w => weighted_pos (populationTransfer x p) (crystalPopulation x p s) ?_ ?_ N v w (h v w)⟩
  · intro i j
    exact (mul_nonneg (pow_nonneg hs.le _) (Nat.cast_nonneg _)).trans (crystal_bounds hs.le h1 x i.val j.val).1
  · intro i j hpos
    have hT : 0<(colourTransfer x i.val j.val:ℝ) := by exact_mod_cast hpos
    exact (mul_pos (pow_pos hs _) hT).trans_le (crystal_bounds hs.le h1 x i.val j.val).1

end Baxter.XYZ.Honeycomb

