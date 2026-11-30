/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZFace

noncomputable section
open Matrix
namespace Baxter.XYZ

/-- An affine product on the elliptic phase curve and its three orthogonal
single-site variations. Their relative lengths are part of the construction. -/
def gapSpinors (z : ℝ) : Fin 3 → Spinor :=
  ![slope 0, slope (Real.sqrt z), slope (-(Real.sqrt z : ℂ))]

def gapTangents (z : ℝ) : Fin 3 → Spinor :=
  let r : ℂ := Real.sqrt z
  let b : ℂ := ((z : ℂ)-1)/2
  ![fun t => if t then 1 else 0, fun t => if t then b else -r*b,
    fun t => if t then b else r*b]

theorem gapSpinors_phase {z : ℝ} (hz : 0 ≤ z) :
    Phase z (gapSpinors z 0) (gapSpinors z 1) (gapSpinors z 2) :=
  phase_exists z hz

theorem gapSpinors_ne_zero (z : ℝ) (i : Fin 3) : gapSpinors z i ≠ 0 := by
  intro he
  have he' := congrFun he false
  fin_cases i <;> simp [gapSpinors, slope] at he'

theorem gapTangents_orthogonal (z : ℝ) (i : Fin 3) :
    ∑ t, star (gapSpinors z i t) * gapTangents z i t = 0 := by
  fin_cases i <;> simp [gapSpinors, gapTangents, slope]

theorem gapTangents_ne_zero {z : ℝ} (hz : z < 1) (i : Fin 3) : gapTangents z i ≠ 0 := by
  intro he
  have h := congrFun he true
  have hn : (z : ℂ) ≠ 1 := by exact_mod_cast hz.ne
  fin_cases i <;> simp [gapTangents, sub_ne_zero.mpr hn] at h

def faceTangentAt (z : ℝ) (i j k : Fin 3) : Triple → ℂ :=
  let u := gapSpinors z
  let v := gapTangents z
  tensor3 (v i) (u j) (u k) + tensor3 (u i) (v j) (u k) + tensor3 (u i) (u j) (v k)

/-- The unweighted single-face tangent is in the physical ground space in every
ordering of the three colours. -/
theorem faceTangentAt_rows {z : ℝ} (hz : 0 ≤ z) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    rows z *ᵥ faceTangentAt z i j k = 0 := by
  have hs : ((Real.sqrt z : ℝ) : ℂ)^2 = (z : ℂ) := by exact_mod_cast Real.sq_sqrt hz
  fin_cases i <;> fin_cases j <;> fin_cases k <;> try contradiction
  all_goals ext t; cases t <;> simp [faceTangentAt, gapSpinors, gapTangents, tensor3, slope, rows,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Bool.xor] <;>
    (try rw [← hs]) <;> ring

theorem faceTangentAt_shifted {z : ℝ} (hz : 0 ≤ z) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    (h z - e z • 1) *ᵥ faceTangentAt z i j k = 0 := by
  rw [physical_gram, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, faceTangentAt_rows hz hij hjk hki,
    Matrix.mulVec_zero, smul_zero]

end Baxter.XYZ
