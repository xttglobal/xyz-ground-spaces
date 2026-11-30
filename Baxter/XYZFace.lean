/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZTriangle
import Mathlib.Analysis.Matrix.Order

/-! The two parity rows in the full computational basis of three physical spins. -/
noncomputable section
open Matrix
open scoped MatrixOrder Kronecker ComplexOrder

namespace Baxter.XYZ

abbrev Spinor := Bool → ℂ
abbrev Triple := Bool × Bool × Bool

def tensor3 (a b c : Spinor) (i : Triple) : ℂ := a i.1 * b i.2.1 * c i.2.2

/-- The three physical single-site spin matrices, in units with ℏ = 1. -/
def sx (i j : Bool) : ℂ := if i = j then 0 else 1 / 2
def sy (i j : Bool) : ℂ := if i = j then 0 else if i then Complex.I / 2 else -Complex.I / 2
def sz (i j : Bool) : ℂ := if i ≠ j then 0 else if i then -1 / 2 else 1 / 2

def bond (Jx Jy Jz : ℂ) (a b i j : Bool) : ℂ :=
  Jx * sx a i * sx b j + Jy * sy a i * sy b j + Jz * sz a i * sz b j

def triangle (Jx Jy Jz : ℂ) (a i : Triple) : ℂ :=
  bond Jx Jy Jz a.1 a.2.1 i.1 i.2.1 * (if a.2.2 = i.2.2 then 1 else 0) +
  bond Jx Jy Jz a.2.1 a.2.2 i.2.1 i.2.2 * (if a.1 = i.1 then 1 else 0) +
  bond Jx Jy Jz a.2.2 a.1 i.2.2 i.1 * (if a.2.1 = i.2.1 then 1 else 0)

/-- The distinguished bit is the common bit of the all-equal word of the block. -/
def rows (z : ℂ) : Matrix Bool Triple ℂ := fun p (a,b,c) =>
  if (xor (xor a b) c) = p then (if a = b ∧ b = c then z else 1) else 0

def h (z : ℝ) : Matrix Triple Triple ℂ := triangle (1+z) (1-z) (((z:ℂ)^2-1)/2)

def e (z : ℝ) : ℂ := XYZTriangle.energy z

/-- A matrix identity derived from the sum of the three two-site XYZ bonds. -/
theorem physical_gram (z : ℝ) :
    h z - e z • 1 = (1/2 : ℂ) • ((rows z)ᴴ * rows z) := by
  ext ⟨a,b,c⟩ ⟨i,j,k⟩
  cases a <;> cases b <;> cases c <;> cases i <;> cases j <;> cases k <;>
    norm_num [h, triangle, bond, sx, sy, sz, e, XYZTriangle.energy, Matrix.one_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, rows, Fintype.sum_bool, Complex.I_sq,
      Bool.xor, Matrix.sub_apply, Matrix.smul_apply] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem physical_posSemidef (z : ℝ) : (h z - e z • 1).PosSemidef := by
  rw [physical_gram]
  exact (posSemidef_conjTranspose_mul_self _).smul (show (0:ℂ) ≤ 1/2 from
    by simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
         Complex.zero_le_real.mpr (show (0:ℝ) ≤ 1/2 by norm_num))

def F (z : ℂ) (a b c : Spinor) : ℂ :=
  z*(a false*b false*c false) + a false*b true*c true +
    a true*b false*c true + a true*b true*c false

def G (z : ℂ) (a b c : Spinor) : ℂ :=
  z*(a true*b true*c true) + a true*b false*c false +
    a false*b true*c false + a false*b false*c true

def Phase (z : ℂ) (a b c : Spinor) : Prop := F z a b c = 0 ∧ G z a b c = 0

theorem product_rows (z : ℂ) (a b c : Spinor) :
    (rows z) *ᵥ tensor3 a b c = 0 ↔ Phase z a b c := by
  simp [funext_iff, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    rows, tensor3, Phase, F, G, Bool.xor, add_assoc, add_left_comm, add_comm,
    Bool.forall_bool, and_comm]

def slope (t : ℂ) : Spinor := fun b => if b then t else 1

theorem phase_exists (z : ℝ) (hz : 0 ≤ z) :
    Phase z (slope 0) (slope (Real.sqrt z)) (slope (-Real.sqrt z)) := by
  have hs : ((Real.sqrt z : ℝ):ℂ)^2 = z := by exact_mod_cast Real.sq_sqrt hz
  constructor
  · simp [F, slope]
    linear_combination -hs
  · simp [G, slope]

end Baxter.XYZ
