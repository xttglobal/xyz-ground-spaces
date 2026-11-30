/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCechRows

noncomputable section
namespace Baxter.XYZ.Cech

variable {n : ℕ}

private theorem columnSign_single (d k : LaurentIndex n) (v : (monomialCube (axesAt d k)).space) :
    (laurentColumn d).sign (DFinsupp.single k v)=DFinsupp.single k ((monomialCube (axesAt d k)).sign v) :=
  DFinsupp.mapRange_single (hf:=fun j => map_zero (monomialCube (axesAt d j)).sign)

theorem multiplyMonomial_sign (d : LaurentIndex n) (s p : Fin n → ℕ) (h : ∀ i,p i≤s i)
    (v : (laurentColumn d).space) :
    (laurentColumn (addPowers d s)).sign (multiplyMonomial d s p h v)=
      multiplyMonomial d s p h ((laurentColumn d).sign v) := by
  classical
  apply LinearMap.congr_fun (x:=v)
    (f:=(laurentColumn (addPowers d s)).sign.comp (multiplyMonomial d s p h))
    (g:=(multiplyMonomial d s p h).comp (laurentColumn d).sign)
  apply DFinsupp.lhom_ext
  intro k a
  change (laurentColumn (addPowers d s)).sign (multiplyMonomial d s p h (DFinsupp.single k a)) =
    multiplyMonomial d s p h ((laurentColumn d).sign (DFinsupp.single k a))
  rw [multiplyMonomial_single d k s p h a,columnSign_single,columnSign_single,multiplyMonomial_single,
    (shiftCoefficient d k s p h).signed]

variable {x y : ℕ} (e : Fin n ≃ Edge x y)

theorem rowBetween_sign (z : ℂ) (v : Cell x y × Bool) (p : Bool) (d d' : LaurentIndex n)
    (hw : d'=addPowers d (rowWidth e v)) (a : (laurentColumn d).space) :
    (laurentColumn d').sign (rowBetween e z v p d d' hw a)=
      rowBetween e z v p d d' hw ((laurentColumn d).sign a) := by
  subst d'
  change (laurentColumn (addPowers d (rowWidth e v))).sign (physicalCechRow e z d v p a)=
    physicalCechRow e z d v p ((laurentColumn d).sign a)
  simp only [physicalCechRow,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (rows z p j • ·) (multiplyMonomial_sign d _ _ (rowPower_le e v j) a)

theorem rowBetween_sign_pow (z : ℂ) (v : Cell x y × Bool) (p : Bool) (d d' : LaurentIndex n)
    (hw : d'=addPowers d (rowWidth e v)) (a : (laurentColumn d).space) (m : ℕ) :
    ((laurentColumn d').sign^m) (rowBetween e z v p d d' hw a)=
      rowBetween e z v p d d' hw (((laurentColumn d).sign^m) a) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ',pow_succ']
    exact (congrArg (laurentColumn d').sign ih).trans (rowBetween_sign e z v p d d' hw _)

end Baxter.XYZ.Cech
