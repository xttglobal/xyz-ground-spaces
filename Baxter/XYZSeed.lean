/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZVolume

/-! Local exchange forced by the four elementary faces of the six-site seed. -/

noncomputable section
open Matrix
namespace Baxter.XYZ

def overwrite {ι : Type*} [DecidableEq ι] (f : Face ι) (s : Word ι) (t : Triple) : Word ι :=
  fun j => if j = f 0 then t.1 else if j = f 1 then t.2.1 else if j = f 2 then t.2.2 else s j

theorem split_overwrite {ι : Type*} [DecidableEq ι] (f : Face ι) (s : Word ι) (j : Triple) :
    split f (overwrite f s j) = (j,(split f s).2) := by
  have h01 := f.injective.ne (by decide : (0:Fin 3) ≠ 1)
  have h02 := f.injective.ne (by decide : (0:Fin 3) ≠ 2)
  have h12 := f.injective.ne (by decide : (1:Fin 3) ≠ 2)
  apply Prod.ext
  · rcases j with ⟨a,b,c⟩
    simp [split_apply, overwrite, h01.symm, h02.symm, h12.symm]
  · funext i
    have he (k) : i.val ≠ f k := fun h => i.2 ⟨k,h.symm⟩
    simp [split_apply, overwrite, he]

/-- One forbidden row on a face with all spectator bits fixed. -/
theorem physical_row {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ℝ)
    (f : Face ι) (v : Word ι → ℂ) (hv : liftFace f (h z - e z • 1) *ᵥ v = 0)
    (s : Word ι) (p : Bool) :
    z * v (overwrite f s (p,p,p)) + v (overwrite f s (p,!p,!p)) +
      v (overwrite f s (!p,p,!p)) + v (overwrite f s (!p,!p,p)) = 0 := by
  have he := congrFun ((lift_zero_iff_rows _ _ _).mp hv (split f s).2) p
  have hs (j) : (split f).symm (j,(split f s).2) = overwrite f s j :=
    (split f).symm_apply_eq.mpr (split_overwrite f s j).symm
  cases p <;> simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, rows, Bool.xor, hs,
    add_assoc, add_comm, add_left_comm] using he

/-- The four triangles abd, bce, def, bde in the order of the certificate. -/
def seedSites : Fin 4 → Fin 3 → Fin 6 := ![![0,1,3], ![1,2,4], ![3,4,5], ![1,3,4]]

def seedFace (t : Fin 4) : Face (Fin 6) :=
  ⟨seedSites t,(show ∀ t, Function.Injective (seedSites t) by decide) t⟩

def seedBits (w : Fin 64) : Word (Fin 6) := fun i => w.val.testBit i.val

private def indexBits (v : Word (Fin 6)) : Fin 64 :=
  let bit := fun i => (v i).toNat
  Fin.ofNat 64 (bit 0 + 2*bit 1 + 4*bit 2 + 8*bit 3 + 16*bit 4 + 32*bit 5)

private theorem bits_index : ∀ v, seedBits (indexBits v) = v := by decide

private def modified (t : Fin 4) (w : Fin 64) (j : Triple) : Fin 64 :=
  indexBits (overwrite (seedFace t) (seedBits w) j)

private theorem seed_row (z : ℝ) (v : Word (Fin 6) → ℂ)
    (hv : ∀ t, liftFace (seedFace t) (h z - e z • 1) *ᵥ v = 0)
    (t : Fin 4) (w : Fin 64) (p : Bool) :
    let A := v ∘ seedBits
    z * A (modified t w (p,p,p)) + A (modified t w (p,!p,!p)) +
      A (modified t w (!p,p,!p)) + A (modified t w (!p,!p,p)) = 0 := by
  simpa only [Function.comp_apply, modified, bits_index] using
    physical_row z _ v (hv t) (seedBits w) p

private def swappedIndex (w : Fin 64) := indexBits (seedBits w ∘ Equiv.swap 0 4)

/-- The four physical face kernels force the exchange of sites a and e on the
entire interval. Each identity below is a polynomial combination of face rows. -/
theorem six_site_exchange (z : ℝ) (hz : 0 < z) (hz' : z < 1) (v : Word (Fin 6) → ℂ)
    (hv : ∀ t, liftFace (seedFace t) (h z - e z • 1) *ᵥ v = 0) (s : Word (Fin 6)) :
    v s = v (s ∘ Equiv.swap 0 4) := by
  let A := v ∘ seedBits
  let Z : ℂ := z
  have h2 : Z^2 - 1 ≠ 0 := by
    dsimp [Z]
    exact_mod_cast (show z^2 - 1 ≠ 0 by nlinarith [mul_pos (sub_pos.mpr hz') (by linarith : 0 < 1+z)])
  have h3 : Z^2 + 3 ≠ 0 := by
    dsimp [Z]
    exact_mod_cast (show z^2 + 3 ≠ 0 by positivity)
  have r0_0 : Z*A 0 + A 10 + A 9 + A 3 = 0 :=
    seed_row z v hv 0 0 false
  have r0_1 : Z*A 15 + A 5 + A 6 + A 12 = 0 :=
    seed_row z v hv 0 15 true
  have r0_3 : Z*A 20 + A 30 + A 29 + A 23 = 0 :=
    seed_row z v hv 0 20 false
  have r0_4 : Z*A 43 + A 33 + A 34 + A 40 = 0 :=
    seed_row z v hv 0 43 true
  have r0_6 : Z*A 48 + A 58 + A 57 + A 51 = 0 :=
    seed_row z v hv 0 48 false
  have r0_7 : Z*A 63 + A 53 + A 54 + A 60 = 0 :=
    seed_row z v hv 0 63 true
  have r0_8 : Z*A 0 + A 20 + A 18 + A 6 = 0 :=
    seed_row z v hv 1 0 false
  have r0_9 : Z*A 23 + A 3 + A 5 + A 17 = 0 :=
    seed_row z v hv 1 23 true
  have r0_10 : Z*A 30 + A 10 + A 12 + A 24 = 0 :=
    seed_row z v hv 1 30 true
  have r0_11 : Z*A 9 + A 29 + A 27 + A 15 = 0 :=
    seed_row z v hv 1 9 false
  have r0_12 : Z*A 54 + A 34 + A 36 + A 48 = 0 :=
    seed_row z v hv 1 54 true
  have r0_13 : Z*A 33 + A 53 + A 51 + A 39 = 0 :=
    seed_row z v hv 1 33 false
  have r0_14 : Z*A 40 + A 60 + A 58 + A 46 = 0 :=
    seed_row z v hv 1 40 false
  have r0_15 : Z*A 63 + A 43 + A 45 + A 57 = 0 :=
    seed_row z v hv 1 63 true
  have r0_16 : Z*A 0 + A 48 + A 40 + A 24 = 0 :=
    seed_row z v hv 2 0 false
  have r0_17 : Z*A 57 + A 9 + A 17 + A 33 = 0 :=
    seed_row z v hv 2 57 true
  have r0_18 : Z*A 58 + A 10 + A 18 + A 34 = 0 :=
    seed_row z v hv 2 58 true
  have r0_19 : Z*A 3 + A 51 + A 43 + A 27 = 0 :=
    seed_row z v hv 2 3 false
  have r0_20 : Z*A 60 + A 12 + A 20 + A 36 = 0 :=
    seed_row z v hv 2 60 true
  have r0_21 : Z*A 5 + A 53 + A 45 + A 29 = 0 :=
    seed_row z v hv 2 5 false
  have r0_22 : Z*A 6 + A 54 + A 46 + A 30 = 0 :=
    seed_row z v hv 2 6 false
  have r0_23 : Z*A 63 + A 15 + A 23 + A 39 = 0 :=
    seed_row z v hv 2 63 true
  have r0_24 : Z*A 0 + A 24 + A 18 + A 10 = 0 :=
    seed_row z v hv 3 0 false
  have r0_27 : Z*A 5 + A 29 + A 23 + A 15 = 0 :=
    seed_row z v hv 3 5 false
  have eq18 : A 18 = A 3 := by
    apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero) h2)
    linear_combination (-Z^2 + 1) * r0_0 + (-1) * r0_1 + (-Z) * r0_3 +
      r0_4 + (Z) * r0_6 + (Z^2 + 1) * r0_8 +
      r0_9 + (2) * r0_10 + (Z) * r0_11 +
      r0_12 + (Z) * r0_14 + (-Z^2 - 1) * r0_16 +
      (-1) * r0_17 + (-2) * r0_18 + (-Z) * r0_19 +
      (-1) * r0_20 + (-Z) * r0_22 + (Z^2 - 1) * r0_24
  have eq20 : A 20 = A 5 := by
    apply mul_left_cancel₀ h2
    linear_combination r0_1 + (Z) * r0_3 + (-1) * r0_8 +
      (-1) * r0_10 + r0_24 + (-Z) * r0_27
  have eq24 : A 24 = A 9 := by
    apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero) h2)
    linear_combination (-Z^2 + 1) * r0_0 + r0_1 + (Z) * r0_3 +
      (-1) * r0_4 + (-Z) * r0_6 + (-Z^2 - 1) * r0_8 +
      (-1) * r0_9 + (-2) * r0_10 + (-Z) * r0_11 +
      (-1) * r0_12 + (-Z) * r0_14 + (Z^2 + 1) * r0_16 +
      r0_17 + (2) * r0_18 + (Z) * r0_19 +
      r0_20 + (Z) * r0_22 + (Z^2 - 1) * r0_24
  have eq30 : A 30 = A 15 := by
    apply mul_left_cancel₀ h2
    linear_combination (-Z) * r0_1 + (-1) * r0_3 + (Z) * r0_8 +
      (Z) * r0_10 + (-Z) * r0_24 + r0_27
  have eq48 : A 48 = A 33 := by
    apply mul_left_cancel₀ h2
    linear_combination r0_4 + (Z) * r0_6 + (-Z) * r0_13 +
      (-Z) * r0_15 + (-1) * r0_16 + (-1) * r0_18 +
      (Z) * r0_21 + (Z) * r0_23 + r0_24 +
      (-Z) * r0_27
  have eq54 : A 54 = A 39 := by
    apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero) h2)
    linear_combination (Z) * r0_1 + r0_3 + (-Z) * r0_4 +
      (-1) * r0_6 + (Z^2 - 1) * r0_7 + (Z) * r0_9 +
      r0_11 + (Z) * r0_12 + (2) * r0_13 +
      r0_14 + (Z^2 + 1) * r0_15 + (-Z) * r0_17 +
      (-1) * r0_19 + (-Z) * r0_20 + (-Z^2 - 1) * r0_21 +
      (-1) * r0_22 + (-2*Z^2) * r0_23 + (Z^2 - 1) * r0_27
  have eq58 : A 58 = A 43 := by
    apply mul_left_cancel₀ h2
    linear_combination (-Z) * r0_4 + (-1) * r0_6 + r0_13 +
      r0_15 + (Z) * r0_16 + (Z) * r0_18 +
      (-1) * r0_21 + (-1) * r0_23 + (-Z) * r0_24 +
      r0_27
  have eq60 : A 60 = A 45 := by
    apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero) h2)
    linear_combination (-Z) * r0_1 + (-1) * r0_3 + (Z) * r0_4 +
      r0_6 + (Z^2 - 1) * r0_7 + (-Z) * r0_9 +
      (-1) * r0_11 + (-Z) * r0_12 + (-2) * r0_13 +
      (-1) * r0_14 + (-Z^2 - 1) * r0_15 + (Z) * r0_17 +
      r0_19 + (Z) * r0_20 + (-Z^2 + 3) * r0_21 +
      r0_22 + (2) * r0_23 + (Z^2 - 1) * r0_27
  have r1_0 : Z*A 11 + A 1 + A 2 + A 8 = 0 :=
    seed_row z v hv 0 11 true
  have r1_1 : Z*A 4 + A 14 + A 13 + A 7 = 0 :=
    seed_row z v hv 0 4 false
  have r1_2 : Z*A 16 + A 26 + A 25 + A 19 = 0 :=
    seed_row z v hv 0 16 false
  have r1_3 : Z*A 31 + A 21 + A 22 + A 28 = 0 :=
    seed_row z v hv 0 31 true
  have r1_4 : Z*A 32 + A 42 + A 41 + A 35 = 0 :=
    seed_row z v hv 0 32 false
  have r1_5 : Z*A 47 + A 37 + A 38 + A 44 = 0 :=
    seed_row z v hv 0 47 true
  have r1_6 : Z*A 59 + A 49 + A 50 + A 56 = 0 :=
    seed_row z v hv 0 59 true
  have r1_7 : Z*A 52 + A 62 + A 61 + A 55 = 0 :=
    seed_row z v hv 0 52 false
  have r1_8 : Z*A 22 + A 2 + A 4 + A 16 = 0 :=
    seed_row z v hv 1 22 true
  have r1_9 : Z*A 1 + A 21 + A 19 + A 7 = 0 :=
    seed_row z v hv 1 1 false
  have r1_10 : Z*A 8 + A 28 + A 26 + A 14 = 0 :=
    seed_row z v hv 1 8 false
  have r1_11 : Z*A 31 + A 11 + A 13 + A 25 = 0 :=
    seed_row z v hv 1 31 true
  have r1_12 : Z*A 32 + A 52 + A 50 + A 38 = 0 :=
    seed_row z v hv 1 32 false
  have r1_13 : Z*A 55 + A 35 + A 37 + A 49 = 0 :=
    seed_row z v hv 1 55 true
  have r1_14 : Z*A 62 + A 42 + A 44 + A 56 = 0 :=
    seed_row z v hv 1 62 true
  have r1_15 : Z*A 41 + A 61 + A 59 + A 47 = 0 :=
    seed_row z v hv 1 41 false
  have r1_16 : Z*A 56 + A 8 + A 16 + A 32 = 0 :=
    seed_row z v hv 2 56 true
  have r1_17 : Z*A 1 + A 49 + A 41 + A 25 = 0 :=
    seed_row z v hv 2 1 false
  have r1_18 : Z*A 2 + A 50 + A 42 + A 26 = 0 :=
    seed_row z v hv 2 2 false
  have r1_19 : Z*A 59 + A 11 + A 19 + A 35 = 0 :=
    seed_row z v hv 2 59 true
  have r1_20 : Z*A 4 + A 52 + A 44 + A 28 = 0 :=
    seed_row z v hv 2 4 false
  have r1_21 : Z*A 61 + A 13 + A 21 + A 37 = 0 :=
    seed_row z v hv 2 61 true
  have r1_23 : Z*A 7 + A 55 + A 47 + A 31 = 0 :=
    seed_row z v hv 2 7 false
  have r1_24 : Z*A 26 + A 2 + A 8 + A 16 = 0 :=
    seed_row z v hv 3 26 true
  have r1_25 : Z*A 1 + A 25 + A 19 + A 11 = 0 :=
    seed_row z v hv 3 1 false
  have r1_31 : Z*A 37 + A 61 + A 55 + A 47 = 0 :=
    seed_row z v hv 3 37 false
  have eq16 : A 16 = A 1 := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr h2)
    linear_combination (-1) * r1_0 + (-Z) * r1_2 + r1_24 +
      (Z) * r1_25
  have eq22 : A 22 = A 7 := by
    apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr h2) h3)
    linear_combination (2*Z) * r1_0 + (2) * r1_1 + (Z^2 + 1) * r1_2 +
      (-Z^2 + 3) * r1_3 + (-Z^2 - 3) * r1_4 + (-Z^2 - 1) * r1_5 +
      (-2*Z^2 - 2) * r1_6 + (-2*Z) * r1_7 + (-Z^3 - Z) * r1_8 +
      (Z^2 - 5) * r1_9 + (-2) * r1_10 + (-4) * r1_11 +
      (Z^2 + 1) * r1_12 + (-Z^2 - 1) * r1_13 + (2) * r1_14 +
      (-2*Z) * r1_15 + (2*Z) * r1_16 + (3*Z^2 + 3) * r1_17 +
      (Z^2 + 1) * r1_18 + (2*Z^2 + 4) * r1_19 + (Z^2 - 1) * r1_20 +
      (2) * r1_21 + (Z^3 + Z) * r1_23 + (-2*Z) * r1_24 +
      (-4*Z^2) * r1_25 + (2*Z) * r1_31
  have eq26 : A 26 = A 11 := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr h2)
    linear_combination (Z) * r1_0 + r1_2 + (-Z) * r1_24 +
      (-1) * r1_25
  have eq28 : A 28 = A 13 := by
    apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr h2) h3)
    linear_combination (-2*Z) * r1_0 + (-2) * r1_1 + (-Z^2 - 1) * r1_2 +
      (-Z^4 - Z^2) * r1_3 + (Z^2 + 3) * r1_4 + (Z^2 + 1) * r1_5 +
      (2*Z^2 + 2) * r1_6 + (2*Z) * r1_7 + (Z^3 + Z) * r1_8 +
      (Z^4 + Z^2 + 2) * r1_9 + (2) * r1_10 + (Z^4 + 2*Z^2 + 1) * r1_11 +
      (-Z^2 - 1) * r1_12 + (Z^2 + 1) * r1_13 + (-2) * r1_14 +
      (2*Z) * r1_15 + (-2*Z) * r1_16 + (-3*Z^2 - 3) * r1_17 +
      (-Z^2 - 1) * r1_18 + (-2*Z^2 - 4) * r1_19 + (-Z^2 + 1) * r1_20 +
      (-2) * r1_21 + (-Z^3 - Z) * r1_23 + (2*Z) * r1_24 +
      (-Z^4 + 2*Z^2 + 3) * r1_25 + (-2*Z) * r1_31
  have eq50 : A 50 = A 35 := by
    apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr h2) h3)
    linear_combination (-2*Z) * r1_0 + (Z^2 + 1) * r1_1 + (-Z^2 - 1) * r1_2 +
      (2*Z^2) * r1_3 + (Z^2 + 1) * r1_5 + (-Z^4 - Z^2 + 2) * r1_6 +
      (2*Z) * r1_7 + (-2*Z) * r1_8 + (-3*Z^2 - 1) * r1_9 +
      (-Z^2 - 1) * r1_10 + (-2*Z^2 - 2) * r1_11 + (-Z^2 - 1) * r1_12 +
      (-2) * r1_13 + (-2) * r1_14 + (-Z^3 - Z) * r1_15 +
      (Z^3 + Z) * r1_16 + (Z^4 + Z^2) * r1_17 + (2) * r1_18 +
      (Z^4 + 2*Z^2 - 1) * r1_19 + (-Z^2 + 1) * r1_20 + (Z^2 + 1) * r1_21 +
      (2*Z) * r1_23 + (2*Z) * r1_24 + (-Z^4 + 2*Z^2 + 3) * r1_25 +
      (-2*Z) * r1_31
  have eq52 : A 52 = A 37 := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr h2)
    linear_combination (-1) * r1_4 + (-1) * r1_5 + (-1) * r1_6 +
      (-Z) * r1_7 + r1_12 + r1_14 +
      r1_17 + r1_19 + (-1) * r1_25 +
      (Z) * r1_31
  have eq56 : A 56 = A 41 := by
    apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr h2) h3)
    linear_combination (2*Z) * r1_0 + (-Z^2 - 1) * r1_1 + (Z^2 + 1) * r1_2 +
      (-2*Z^2) * r1_3 + (-Z^2 - 1) * r1_5 + (-Z^2 + 1) * r1_6 +
      (-2*Z) * r1_7 + (2*Z) * r1_8 + (3*Z^2 + 1) * r1_9 +
      (Z^2 + 1) * r1_10 + (2*Z^2 + 2) * r1_11 + (Z^2 + 1) * r1_12 +
      (2) * r1_13 + (2) * r1_14 + (Z^3 + Z) * r1_15 +
      (-Z^3 - Z) * r1_16 + (Z^2 - 3) * r1_17 + (-2) * r1_18 +
      (-2) * r1_19 + (Z^2 - 1) * r1_20 + (-Z^2 - 1) * r1_21 +
      (-2*Z) * r1_23 + (-2*Z) * r1_24 + (-4*Z^2) * r1_25 +
      (2*Z) * r1_31
  have eq62 : A 62 = A 47 := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr h2)
    linear_combination (Z) * r1_4 + (Z) * r1_5 + (Z) * r1_6 +
      r1_7 + (-Z) * r1_12 + (-Z) * r1_14 +
      (-Z) * r1_17 + (-Z) * r1_19 + (Z) * r1_25 +
      (-1) * r1_31
  have he (w : Fin 64) : A w = A (swappedIndex w) := by
    fin_cases w <;> first | rfl | assumption | symm; assumption
  simpa only [A, Function.comp_apply, swappedIndex, bits_index] using he (indexBits s)

end Baxter.XYZ
