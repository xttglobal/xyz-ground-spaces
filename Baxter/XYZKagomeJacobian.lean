/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZSpaces

/-! The common relations of the six physical triangle Jacobians used in §5. -/
noncomputable section
namespace Baxter.XYZ

abbrev RowPair := ℂ × ℂ

def pairContract (a b : RowPair) := a.1*b.1 + a.2*b.2

/-- Partial derivatives of the two white equations in affine spinor
coordinates, multiplied by the corresponding coordinate velocities. -/
def jacobianColumns (z : ℂ) (q t : Fin 3 → ℂ) : Fin 3 → RowPair :=
  ![(t 0*(q 1+q 2), t 0*(1+z*q 1*q 2)),
    (t 1*(q 0+q 2), t 1*(1+z*q 0*q 2)),
    (t 2*(q 0+q 1), t 2*(1+z*q 0*q 1))]

def testColumns (z s : ℂ) : Fin 3 → RowPair :=
  let h := 1-z^2
  ![(0,-2*h),(-s*h,h),(s*h,h)]

theorem test_columns_are_jacobian (z s : ℂ) (hs : s^2=z) :
    jacobianColumns z ![0,s,-s] ![-2,1-z^2,1-z^2] = testColumns z s := by
  funext i
  fin_cases i <;> apply Prod.ext <;>
    simp [jacobianColumns, testColumns, Matrix.cons_val] <;> ring_nf
  rw [hs, pow_two]

theorem test_columns_sum (z s : ℂ) : ∑ i, testColumns z s i = 0 := by
  apply Prod.ext <;> simp [Fin.sum_univ_three, testColumns]
  ring

theorem test_columns_noncollinear (z s : ℂ) :
    let D := testColumns z s
    ((D 0).1 - (D 1).1)*((D 1).2 - (D 2).2) -
      ((D 0).2 - (D 1).2)*((D 1).1 - (D 2).1) = -6*s*(1-z^2)^2 := by
  simp [testColumns]
  ring

/-- The permutations of one smooth phase already separate the two components
of every difference among the three relation coefficients. -/
theorem six_permutations_force_equal (z s : ℂ) (hs : s ≠ 0) (hz : 1-z^2 ≠ 0)
    (l : Fin 3 → RowPair)
    (h : ∀ p : Fin 3 → Fin 3, Function.Injective p →
      ∑ j, pairContract (l j) (testColumns z s (p j)) = 0) :
    l 0 = l 1 ∧ l 1 = l 2 := by
  have h012 := h ![0,1,2] (by decide)
  have h021 := h ![0,2,1] (by decide)
  have h102 := h ![1,0,2] (by decide)
  have h120 := h ![1,2,0] (by decide)
  have h210 := h ![2,1,0] (by decide)
  simp only [Fin.sum_univ_three, testColumns, pairContract, Matrix.cons_val] at *
  have h01 : (l 0).1 = (l 1).1 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hs) hz)
    linear_combination h210 - h120
  have h12 : (l 1).1 = (l 2).1 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hs) hz)
    linear_combination h021 - h012
  rw [h01,h12] at h012 h102 h120
  constructor
  · exact Prod.ext h01 (by
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (3:ℂ) ≠ 0) hz)
      linear_combination h102 - h012)
  · exact Prod.ext h12 (by
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (3:ℂ) ≠ 0) hz)
      linear_combination h120 - h102)

theorem white_assignment_constant_of_neighbours {x y : ℕ} [NeZero x] [NeZero y] {V : Type*}
    (l : Cell x y → V)
    (h : ∀ u, l (whiteEnd (u,0)) = l (whiteEnd (u,1)) ∧
      l (whiteEnd (u,1)) = l (whiteEnd (u,2))) :
    ∀ u, l u = l (0,0) := by
  have hx (i : ZMod x) (j : ZMod y) : l (i+1,j) = l (i,j) := by
    simpa [whiteEnd] using (h (i+1,j)).1
  have hy (i : ZMod x) (j : ZMod y) : l (i,j+1) = l (i,j) := by
    simpa [whiteEnd] using (h (i,j+1)).1.trans (h (i,j+1)).2
  have stepX (n : ℕ) (j : ZMod y) : l (n,j) = l (0,j) := by
    induction n with
    | zero => simp
    | succ k ih => simpa only [Nat.cast_succ] using (hx k j).trans ih
  have stepY (n : ℕ) : l (0,n) = l (0,0) := by
    induction n with
    | zero => simp
    | succ k ih => simpa only [Nat.cast_succ] using (hy 0 k).trans ih
  rintro ⟨i,j⟩
  simpa using (stepX i.val j).trans (by simpa using stepY j.val : l (0,j) = l (0,0))

/-- On every rectangular honeycomb torus, the common relations of all six
permuted tests are exactly the coefficient vectors constant on white cells. -/
theorem kagome_common_jacobian_relations {x y : ℕ} [NeZero x] [NeZero y] (z : ℝ)
    (hz : 0 < z) (hz' : z < 1) (c : Edge x y → Fin 3) (hc : Proper c)
    (l : Cell x y → RowPair) :
    (∀ (u : Cell x y) (p : Equiv.Perm (Fin 3)), ∑ j, pairContract (l (whiteEnd (u,j)))
      (testColumns z (Real.sqrt z) (p (c (u,j)))) = 0) ↔ ∀ u, l u = l (0,0) := by
  constructor
  · intro he
    apply white_assignment_constant_of_neighbours l
    intro u
    have hs : (Real.sqrt z : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hz).ne'
    have ha : (1:ℂ)-(z:ℂ)^2 ≠ 0 := by
      exact_mod_cast (show 1-z^2 ≠ 0 by nlinarith [mul_pos (sub_pos.mpr hz') (by linarith : 0<1+z)])
    let C := Equiv.ofBijective (fun j => c (u,j))
      (Finite.injective_iff_bijective.mp (hc (u,false)))
    apply six_permutations_force_equal (z:ℂ) (Real.sqrt z) hs ha (fun j => l (whiteEnd (u,j)))
    intro p hp
    let P := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp)
    simpa [C, P] using he u (C.symm.trans P)
  · intro he u p
    let C := Equiv.ofBijective (fun j => c (u,j))
      (Finite.injective_iff_bijective.mp (hc (u,false)))
    simp_rw [he (whiteEnd (u,_))]
    change ∑ j, pairContract _ (testColumns z (Real.sqrt z) ((C.trans p) j)) = 0
    rw [Equiv.sum_comp (C.trans p) (fun j => pairContract (l (0,0)) (testColumns z (Real.sqrt z) j))]
    simp [Fin.sum_univ_three, testColumns, pairContract]
    ring

end Baxter.XYZ
