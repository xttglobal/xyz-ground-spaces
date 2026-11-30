/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

noncomputable section

namespace Baxter.XYZTriangle

/-- Spin-half XYZ Hamiltonian on one face in each computational parity sector.
The first basis state is all-up or all-down, the other three differ by two flips.
A flip of equal spins has amplitude (Jx-Jy)/4, and of opposite spins (Jx+Jy)/4. -/
def face (z : ℂ) (v : Fin 4 → ℂ) : Fin 4 → ℂ :=
  let jz := (z ^ 2 - 1) / 2
  ![3 * jz / 4 * v 0 + z / 2 * (v 1 + v 2 + v 3),
    -jz / 4 * v 1 + (z * v 0 + v 2 + v 3) / 2,
    -jz / 4 * v 2 + (z * v 0 + v 1 + v 3) / 2,
    -jz / 4 * v 3 + (z * v 0 + v 1 + v 2) / 2]

def energy (z : ℂ) : ℂ := -(3 + z ^ 2) / 8

def constraint (z : ℂ) (v : Fin 4 → ℂ) : ℂ := z * v 0 + v 1 + v 2 + v 3

/-- Exact rank-one factorization of the shifted XYZ Hamiltonian. -/
theorem factorization (z : ℂ) (v : Fin 4 → ℂ) (i : Fin 4) :
    face z v i - energy z * v i = ![z, 1, 1, 1] i * constraint z v / 2 := by
  fin_cases i <;> simp [face, energy, constraint, Matrix.cons_val] <;> ring

theorem eigenspace_iff (z : ℂ) (v : Fin 4 → ℂ) :
    (∀ i, face z v i = energy z * v i) ↔ constraint z v = 0 := by
  constructor
  · intro h
    have hf := factorization z v 1
    rw [h, sub_self] at hf
    change 0 = 1 * constraint z v / 2 at hf
    linear_combination -2 * hf
  · intro h i
    have hf := factorization z v i
    rw [h, mul_zero, zero_div] at hf
    exact sub_eq_zero.mp hf

/-- The two trilinear equations characterize products at the face energy.
Homogeneous spinors include all charts, including a vanishing first component. -/
theorem product_at_face_energy (z : ℂ) (a b c : Fin 2 → ℂ) :
    let even : Fin 4 → ℂ := ![a 0*b 0*c 0, a 0*b 1*c 1, a 1*b 0*c 1, a 1*b 1*c 0]
    let odd : Fin 4 → ℂ := ![a 1*b 1*c 1, a 1*b 0*c 0, a 0*b 1*c 0, a 0*b 0*c 1]
    ((∀ i, face z even i = energy z * even i) ∧
     (∀ i, face z odd i = energy z * odd i)) ↔
      z*(a 0*b 0*c 0) + a 0*b 1*c 1 + a 1*b 0*c 1 + a 1*b 1*c 0 = 0 ∧
      z*(a 1*b 1*c 1) + a 1*b 0*c 0 + a 0*b 1*c 0 + a 0*b 0*c 1 = 0 := by
  dsimp only
  rw [eigenspace_iff, eigenspace_iff]
  rfl

end Baxter.XYZTriangle
