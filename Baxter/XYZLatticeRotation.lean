/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZBondCovariance
import Baxter.XYZOriginalUnits

noncomputable section
open Matrix
namespace Baxter.XYZ

theorem rotate_spinBond {A : Type*} [Fintype A] [DecidableEq A]
    {π : Equiv.Perm (Fin 3)} (U : SpinAxisChange π) (J : Fin 3 → ℂ) (k : ℕ)
    (a b : A) (hab : a≠b) :
    let R := spinRotation U (A × Fin k)
    R * spinBond (J 0) (J 1) (J 2) k a b * Rᴴ =
      spinBond (J (π.symm 0)) (J (π.symm 1)) (J (π.symm 2)) k a b := by
  dsimp only
  simp only [spinBond,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact rotate_bond U J (a,i) (b,j) (fun h => hab (congrArg Prod.fst h))

theorem rotate_triangular_hamiltonian {x y : ℕ} [NeZero x] [NeZero y]
    (hx : 2≤x) (hy : 2≤y) (k : ℕ) {π : Equiv.Perm (Fin 3)}
    (U : SpinAxisChange π) (J : Fin 3 → ℂ) :
    let R := spinRotation U (Cell x y × Fin k)
    R * triangularBondSum k (J 0) (J 1) (J 2) * Rᴴ =
      triangularBondSum k (J (π.symm 0)) (J (π.symm 1)) (J (π.symm 2)) := by
  letI : Fact (1<x) := ⟨hx⟩
  letI : Fact (1<y) := ⟨hy⟩
  have distinct (u d : Cell x y) (h : d≠0) : u≠u+d := fun eq =>
    h (add_left_cancel (show u+d=u+0 by simpa using eq.symm))
  have dx : ((1,0) : Cell x y)≠0 := fun h => one_ne_zero (congrArg Prod.fst h)
  have dy : ((0,1) : Cell x y)≠0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have dz : ((1,0) : Cell x y)-(0,1)≠0 := by
    intro h
    have h' : (1 : ZMod x)-0=0 := congrArg Prod.fst h
    exact one_ne_zero (by simpa only [sub_zero] using h')
  dsimp only
  simp only [triangularBondSum,Matrix.mul_sum,Matrix.sum_mul,mul_add,add_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [rotate_spinBond U J k u _ (distinct _ _ dx), rotate_spinBond U J k u _ (distinct _ _ dy),
    rotate_spinBond U J k u _ (distinct _ _ dz)]

theorem rotate_kagome_hamiltonian (x y : ℕ) [NeZero x] [NeZero y] {π : Equiv.Perm (Fin 3)}
    (U : SpinAxisChange π) (J : Fin 3 → ℂ) :
    let R := spinRotation U (Edge x y)
    R * kagomeBondSum x y (J 0) (J 1) (J 2) * Rᴴ =
      kagomeBondSum x y (J (π.symm 0)) (J (π.symm 1)) (J (π.symm 2)) := by
  dsimp only
  simp only [kagomeBondSum,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro i _
  exact rotate_bond U J _ _ ((honeycombFace v).injective.ne ((by decide : ∀ i : Fin 3, i≠i+1) i))

end Baxter.XYZ

