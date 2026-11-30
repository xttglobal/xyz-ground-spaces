/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechChartGrade
import Baxter.XYZKagomeCechLaurent

noncomputable section
namespace Baxter.XYZ.Cech

variable {n : ℕ}

def laurentGrade (d : LaurentIndex n) (q : ℤ) : Submodule ℂ (laurentColumn d).space where
  carrier := {v | ∀ k, v k ∈ cubeGrade (axesAt d k) q}
  zero_mem' _ := Submodule.zero_mem _
  add_mem' hv hw k := Submodule.add_mem _ (hv k) (hw k)
  smul_mem' a _ hv k := Submodule.smul_mem _ a (hv k)

theorem shiftCoefficient_grade (d k : LaurentIndex n) (w p : Fin n → ℕ) (hp : ∀ i,p i ≤ w i)
    (v : (monomialCube (axesAt d k)).space) (q : ℤ) (hg : v ∈ cubeGrade _ q) :
    (shiftCoefficient d k w p hp).map v ∈ cubeGrade _ q := by
  apply (cubeGrade_iff_chart ..).mpr
  intro cell hl hq
  rw [(shiftCoefficient d k w p hp).coefficient]
  apply (cubeGrade_iff_chart _ _ _).mp hg cell _ hq
  simpa [axesAt] using hl

theorem multiplyMonomial_grade (d : LaurentIndex n) (w p : Fin n → ℕ) (hp : ∀ i,p i ≤ w i)
    (q : ℤ) {v : (laurentColumn d).space} (hg : v ∈ laurentGrade d q) :
    multiplyMonomial d w p hp v ∈ laurentGrade (addPowers d w) q := by
  classical
  induction v using DFinsupp.induction with
  | h0 => simp
  | ha k b u hzero _ ih =>
    have hsub (k' : LaurentIndex n) (v : (monomialCube (axesAt d k')).space)
        (hv : v ∈ cubeGrade _ q) : DFinsupp.single k' v ∈ laurentGrade d q := by
      intro j
      by_cases e : j=k'
      · subst j; simpa using hv
      · simp [DFinsupp.single_eq_of_ne e]
    have hsingle : b ∈ cubeGrade _ q := by simpa [hzero] using hg k
    have hu : u ∈ laurentGrade d q := by
      convert (laurentGrade d q).sub_mem hg (hsub k b hsingle) using 1
      abel
    rw [map_add,multiplyMonomial_single]
    apply Submodule.add_mem _ _ (ih hu)
    intro j
    by_cases e : j = addPowers k p
    · subst j
      simpa using shiftCoefficient_grade d k w p hp b q hsingle
    · simp [DFinsupp.single_eq_of_ne e]

end Baxter.XYZ.Cech
