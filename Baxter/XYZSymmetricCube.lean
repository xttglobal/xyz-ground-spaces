/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-! The two homogeneous physical rows on separately symmetric spinors,
written in the basis indexed by the three numbers of down constituents. -/
namespace Baxter.XYZ

abbrev Coeff := ℕ → ℕ → ℕ → ℂ

def CubeRows (z : ℂ) (n : ℕ) (v : Coeff) : Prop :=
  ∀ i < n, ∀ j < n, ∀ k < n,
    z*v i j k + v i (j+1) (k+1) + v (i+1) j (k+1) + v (i+1) (j+1) k = 0 ∧
    z*v (i+1) (j+1) (k+1) + v (i+1) j k + v i (j+1) k + v i j (k+1) = 0

private def rot (v : Coeff) : Coeff := fun i j k => v j k i

private theorem rotate_rows {v : Coeff} {z : ℂ} {n : ℕ} (h : CubeRows z n v) :
    CubeRows z n (rot v) := by
  intro i hi j hj k hk
  obtain ⟨a,b⟩ := h j hj k hk i hi
  exact ⟨by dsimp [rot]; linear_combination a, by dsimp [rot]; linear_combination b⟩

/-- The two boundary equations on one outer layer when the interior vanishes.
The two initial entries determine the entire square. -/
private theorem plane_zero (z : ℂ) (hz : z ≠ 0) (n : ℕ) (hn : 2 ≤ n) (q : ℕ → ℕ → ℂ)
    (h : ∀ i, i+1 < n → ∀ j, j+1 < n →
      q i (j+1) + q (i+1) j = 0 ∧ z*q (i+1) (j+1) + q i j = 0)
    (h0 : q 0 0 = 0) (h1 : q 0 1 = 0) :
    ∀ i < n, ∀ j < n, q i j = 0 := by
  have firstrow : ∀ j < n, q 0 j = 0 := by
    intro j
    induction j using Nat.twoStepInduction with
    | zero => exact fun _ => h0
    | one => exact fun _ => h1
    | more j ih _ =>
      intro hj
      have hmid := (h 0 (by omega) j (by omega)).2
      rw [ih (by omega), add_zero] at hmid
      have e := (h 0 (by omega) (j+1) (by omega)).1
      rw [mul_eq_zero.mp hmid |>.resolve_left hz, add_zero] at e
      exact e
  intro i
  induction i with
  | zero => exact fun _ => firstrow
  | succ i ih =>
    intro hi j hj
    cases j with
    | zero =>
      have e := (h i hi 0 (by omega)).1
      rw [ih (by omega) 1 (by omega), zero_add] at e
      exact e
    | succ j =>
      have e := (h i hi j hj).2
      rw [ih (by omega) j (by omega), add_zero] at e
      exact (mul_eq_zero.mp e).resolve_left hz

private def InnerZero (v : Coeff) (N : ℕ) := ∀ i < N, ∀ j < N, ∀ k < N, v i j k = 0

private theorem rotate_inner {v : Coeff} {n : ℕ} (h : InnerZero v n) : InnerZero (rot v) n :=
  fun _ hi _ hj _ hk => h _ hj _ hk _ hi

private theorem single_face {z : ℂ} (hz : z ≠ 0) {v : Coeff} {m : ℕ} (hm : 0 < m)
    (h : CubeRows z (m+1) v) (hI : InnerZero v (m+1))
    (ha : v (m+1) 0 0 = 0) (hb : v (m+1) 0 1 = 0) :
    ∀ j < m+1, ∀ k < m+1, v (m+1) j k = 0 := by
  apply plane_zero z hz _ (by omega) _ _ ha hb
  intro j hj k hk
  obtain ⟨a,b⟩ := h m (by omega) j (by omega) k (by omega)
  rw [hI m (by omega) j (by omega) k (by omega), hI m (by omega) _ hj _ hk] at a
  rw [hI m (by omega) _ hj k (by omega), hI m (by omega) j (by omega) _ hk] at b
  exact ⟨by linear_combination a, by linear_combination b⟩

private theorem double_face {z : ℂ} (hz : z ≠ 0) {v : Coeff} {m : ℕ} (hm : 0 < m)
    (h : CubeRows z (m+1) v) (hI : InnerZero v (m+1))
    (ha : ∀ j < m+1, ∀ k < m+1, v (m+1) j k = 0)
    (hb : ∀ i < m+1, ∀ k < m+1, v i (m+1) k = 0) :
    ∀ k < m+1, v (m+1) (m+1) k = 0 := by
  intro k hk
  cases k with
  | zero =>
    have a := (h m (by omega) m (by omega) 0 (by omega)).1
    rw [hI m (by omega) m (by omega) 0 (by omega),
      ha m (by omega) 1 (by omega), hb m (by omega) 1 (by omega)] at a
    simpa using a
  | succ k =>
    have b := (h m (by omega) m (by omega) k (by omega)).2
    rw [ha m (by omega) k (by omega), hb m (by omega) k (by omega),
      hI m (by omega) m (by omega) _ hk] at b
    simpa [hz] using b

/-- Six entries for each shell r=1,...,n. -/
def shellData (v : Coeff) (r : ℕ) : Fin 6 → ℂ :=
  ![v r 0 0, v r 0 1, v 0 0 r, v 0 1 r, v 0 r 0, v 1 r 0]

/-- The restriction to 6n explicit entries is injective on the symmetric
triangle kernel. This holds at every nonzero complex parameter. -/
theorem cube_zero_of_shells (z : ℂ) (hz : z ≠ 0) (n : ℕ) (hn : 0 < n)
    (v : Coeff) (h : CubeRows z n v)
    (ha : ∀ r, 0 < r → r ≤ n → shellData v r = 0) :
    ∀ i ≤ n, ∀ j ≤ n, ∀ k ≤ n, v i j k = 0 := by
  induction n with
  | zero => omega
  | succ m ih =>
    have A := ha (m+1) (by omega) le_rfl
    have a := congrFun A 0
    have b := congrFun A 1
    have c := congrFun A 2
    have d := congrFun A 3
    have e := congrFun A 4
    have f := congrFun A 5
    simp only [shellData, Matrix.cons_val, Pi.zero_apply] at a b c d e f
    by_cases hm : m = 0
    · subst m
      obtain ⟨hF,hG⟩ := h 0 (by decide) 0 (by decide) 0 (by decide)
      simp only [Nat.zero_add, a,b,c,d,e,f,add_zero,mul_eq_zero,hz,false_or] at hF hG
      intro i hi j hj k hk
      interval_cases i <;> interval_cases j <;> interval_cases k <;> assumption
    have hI : InnerZero v (m+1) := fun i hi j hj k hk =>
      ih (by omega) (fun u hu w hw t ht => h u (by omega) w (by omega) t (by omega))
        (fun r hr hr' => ha r hr (by omega)) i (by omega) j (by omega) k (by omega)
    have X := single_face hz (Nat.pos_of_ne_zero hm) h hI a b
    have Y := single_face hz (Nat.pos_of_ne_zero hm) (rotate_rows (rotate_rows h))
      (rotate_inner (rotate_inner hI)) e f
    have Z := single_face hz (Nat.pos_of_ne_zero hm) (rotate_rows h) (rotate_inner hI) c d
    have XY := double_face hz (Nat.pos_of_ne_zero hm) h hI X (fun i hi k hk => Y k hk i hi)
    have YZ := double_face hz (Nat.pos_of_ne_zero hm) (rotate_rows (rotate_rows h))
      (rotate_inner (rotate_inner hI)) Y (fun i hi k hk => Z k hk i hi)
    have ZX := double_face hz (Nat.pos_of_ne_zero hm) (rotate_rows h)
      (rotate_inner hI) Z (fun i hi k hk => X k hk i hi)
    have corner := (h m (by omega) m (by omega) m (by omega)).2
    rw [X m (by omega) m (by omega), show v m (m+1) m = 0 from Y m (by omega) m (by omega),
      show v m m (m+1) = 0 from Z m (by omega) m (by omega)] at corner
    simp only [add_zero, mul_eq_zero, hz, false_or] at corner
    intro i hi j hj k hk
    rcases lt_or_eq_of_le hi with hi|rfl <;> rcases lt_or_eq_of_le hj with hj|rfl <;>
      rcases lt_or_eq_of_le hk with hk|rfl
    · exact hI _ hi _ hj _ hk
    · exact Z i hi j hj
    · exact Y k hk i hi
    · exact YZ i hi
    · exact X j hj k hk
    · exact ZX j hj
    · exact XY k hk
    · exact corner

end Baxter.XYZ
