/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZLattices

namespace Baxter.XYZ.KoszulIncidence

variable {x y : ℕ}

def left (u : Cell x y) : Cell x y := (u.1-1,u.2)
def down (u : Cell x y) : Cell x y := (u.1,u.2-1)
def right (u : Cell x y) : Cell x y := (u.1+1,u.2)
def up (u : Cell x y) : Cell x y := (u.1,u.2+1)

@[simp] theorem left_right (u : Cell x y) : left (right u) = u := by simp [left, right]
@[simp] theorem down_up (u : Cell x y) : down (up u) = u := by simp [down, up]

theorem right_ne (hx : 2 ≤ x) (u : Cell x y) : right u ≠ u := by
  letI : Nontrivial (ZMod x) := ZMod.nontrivial_iff.mpr (by omega)
  intro he
  have h : u.1 + 1 = u.1 := congrArg Prod.fst he
  simp at h

theorem up_ne (hy : 2 ≤ y) (u : Cell x y) : up u ≠ u := by
  letI : Nontrivial (ZMod y) := ZMod.nontrivial_iff.mpr (by omega)
  intro he
  have h : u.2 + 1 = u.2 := congrArg Prod.snd he
  simp at h

theorem right_ne_up (hx : 2 ≤ x) (u : Cell x y) : right u ≠ up u := by
  intro he
  have hh : (right u).1 = (up u).1 := congrArg Prod.fst he
  exact right_ne hx u (Prod.ext hh rfl)

private theorem periodic_line {n : ℕ} [NeZero n] (P : ZMod n → Prop)
    (h : ∀ a, P a → P (a-1)) {a : ZMod n} (ha : P a) (b : ZMod n) : P b := by
  have hn (k : ℕ) : P (a-k) := by
    induction k with
    | zero => simpa using ha
    | succ k ih => simpa [sub_sub, Nat.cast_add] using h (a-k) ih
  simpa only [ZMod.natCast_zmod_val, sub_sub_cancel] using hn (a-b).val

theorem full_of_predecessors [NeZero x] [NeZero y] (P : Cell x y → Prop)
    (h : ∀ u, P u → P (left u) ∧ P (down u)) {a : Cell x y} (ha : P a)
    (b : Cell x y) : P b := by
  have row (j : ZMod y) (i k : ZMod x) (hi : P (i,j)) : P (k,j) :=
    periodic_line _ (fun s hs => (h (s,j) hs).1) hi k
  have col (i : ZMod x) (j k : ZMod y) (hj : P (i,j)) : P (i,k) :=
    periodic_line _ (fun s hs => (h (i,s) hs).2) hj k
  exact col b.1 a.2 b.2 (row a.2 a.1 b.1 ha)

/-- Removing one cell leaves the directed predecessor grid strongly connected.
A whole row and a whole column avoiding the removed cell meet at their crossing. -/
theorem full_off_one [NeZero x] [NeZero y] (hx : 2 ≤ x) (hy : 2 ≤ y)
    (d : Cell x y) (P : Cell x y → Prop)
    (h : ∀ u ≠ d, P u → P (left u) ∧ P (down u))
    {a : Cell x y} (had : a ≠ d) (ha : P a) {b : Cell x y} (hbd : b ≠ d) : P b := by
  letI : Nontrivial (ZMod x) := ZMod.nontrivial_iff.mpr (by omega)
  letI : Nontrivial (ZMod y) := ZMod.nontrivial_iff.mpr (by omega)
  have row (j : ZMod y) (hj : j ≠ d.2) (i k : ZMod x) (hi : P (i,j)) : P (k,j) :=
    periodic_line _ (fun s hs => (h (s,j) (fun he => hj (congrArg Prod.snd he)) hs).1) hi k
  have col (i : ZMod x) (hi : i ≠ d.1) (j k : ZMod y) (hj : P (i,j)) : P (i,k) :=
    periodic_line _ (fun s hs => (h (i,s) (fun he => hi (congrArg Prod.fst he)) hs).2) hj k
  have hX : d.1+1 ≠ d.1 := by simp
  have hY : d.2+1 ≠ d.2 := by simp
  have cross : P (d.1+1,d.2+1) := by
    by_cases hj : a.2 = d.2
    · have hi : a.1 ≠ d.1 := fun he => had (Prod.ext he hj)
      exact row _ hY _ _ (col _ hi _ _ ha)
    · exact col _ hX _ _ (row _ hj _ _ ha)
  by_cases hj : b.2 = d.2
  · have hi : b.1 ≠ d.1 := fun he => hbd (Prod.ext he hj)
    exact col _ hi _ _ (row _ hY _ _ cross)
  · exact row _ hj _ _ (col _ hX _ _ cross)

/-- A parse of the three black faces at a white site. -/
theorem honeycomb_black_neighbours (u : Cell x y) :
    (fun d => (honeycombFace (u,true) d).1) = ![u,right u,up u] := by
  funext d
  fin_cases d <;> rfl

end Baxter.XYZ.KoszulIncidence
