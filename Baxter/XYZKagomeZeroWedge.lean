/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeKoszulWedge

/-! The first two exterior degrees and the row-combination
differential in the chart wedge complex. -/
noncomputable section
namespace Baxter.XYZ.Cech.WedgeBlock

variable {R : Type} [CommRing R] [Algebra ℂ R]

def zeroForm : (rows : List R) → R →ₗ[ℂ] (chart rows).wedge.block.space
  | [] => LinearMap.id
  | _::rows => (zeroForm rows).prod 0

theorem zeroForm_closed (rows : List R) (r : R) : (chart rows).wedge.block.D (zeroForm rows r)=0 := by
  induction rows with
  | nil => rfl
  | cons f fs ih =>
    apply Prod.ext
    · change (chart fs).wedge.block.D (zeroForm fs r)+((chart fs).scalar f).act 0=0
      rw [ih,map_zero,add_zero]
    · change -(chart fs).wedge.block.D 0=0
      rw [map_zero,neg_zero]

theorem zeroForm_scalar (rows : List R) (r s : R) :
    ((chart rows).scalar r).act (zeroForm rows s)=zeroForm rows (r*s) := by
  induction rows with
  | nil => rfl
  | cons f fs ih =>
    exact Prod.ext ih (map_zero ((chart fs).scalar r).act)

variable {ι : Type}

def oneForm (r p : ι → R) : (indices : List ι) → (chart (indices.map r)).wedge.block.space
  | [] => 0
  | i::is => (oneForm r p is,zeroForm (is.map r) (p i))

/-- The overlap one-form can realize any linear combination of its
physical rows with Laurent coefficients. -/
theorem oneForm_differential (r p : ι → R) (indices : List ι) :
    (chart (indices.map r)).wedge.block.D (oneForm r p indices) =
      zeroForm (indices.map r) ((indices.map (fun i => p i*r i)).sum) := by
  induction indices with
  | nil => rfl
  | cons i is ih =>
    apply Prod.ext
    · change (chart (is.map r)).wedge.block.D (oneForm r p is)+
        ((chart (is.map r)).scalar (r i)).act (zeroForm (is.map r) (p i)) =
        zeroForm (is.map r) (p i*r i+(is.map (fun j => p j*r j)).sum)
      rw [ih,zeroForm_scalar,map_add,mul_comm (r i),add_comm]
    · change -(chart (is.map r)).wedge.block.D (zeroForm (is.map r) (p i))=0
      rw [zeroForm_closed,neg_zero]

end Baxter.XYZ.Cech.WedgeBlock
