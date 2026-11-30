/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheVacuum

/-! Monodromy on the physical chain of a fixed length. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe

variable {A : Type*} [CommRing A]

theorem sweep_congr_length (s t : A) (cs : List (Fin 3)) (a : Fin 3)
    (F G : Fin 3 → List (Fin 3) → A) (h : ∀ j w,w.length=cs.length → F j w=G j w) :
    sweep s t a cs F=sweep s t a cs G := by
  induction cs generalizing a F G with
  | nil => exact h _ _ rfl
  | cons c cs ih =>
    apply congrArg (applyVertex s t a c)
    funext p j
    exact ih p _ _ (fun i ds he => h i (j::ds) (by simp [he]))

def lengthPart (n : ℕ) (f : Wave A) (cs : List (Fin 3)) : A := if cs.length=n then f cs else 0

theorem entry_lengthPart (s t : A) (a b : Fin 3) (n : ℕ) (f : Wave A) :
    entry s t a b (lengthPart n f)=lengthPart n (entry s t a b f) := by
  funext cs
  change sweep s t a cs (fun p w => if p=b then lengthPart n f w else 0)=_
  by_cases hn : cs.length=n
  · have eq := sweep_congr_length s t cs a (fun j w => if j=b then lengthPart n f w else 0) (fun p w => if p=b then f w else 0)
      (fun j w hw => by simp [lengthPart,hw,hn])
    rw [eq]; exact (if_pos hn).symm
  · have eq := sweep_congr_length s t cs a (fun j w => if j=b then lengthPart n f w else 0) (fun _ _ => 0)
      (fun j w hw => by simp [lengthPart,hw,hn])
    rw [eq,sweep_zero]; exact (if_neg hn).symm

abbrev seed (n : ℕ) : Wave A := lengthPart n vacuum

theorem seed_A (s t : A) (n : ℕ) : entry s t 0 0 (seed n)=equalWeight s t ^ n • seed n := by
  rw [show seed (A:=A) n=lengthPart n vacuum from rfl,entry_lengthPart]
  funext cs
  by_cases hc : cs.length=n <;> simp [lengthPart,hc,vacuum_A]

theorem seed_D (s t : A) (n : ℕ) (a b : Fin 2) :
    entry s t a.succ b.succ (seed n)=if a=b then distinctWeight s t ^ n • seed n else 0 := by
  rw [show seed (A:=A) n=lengthPart n vacuum from rfl,entry_lengthPart]
  funext cs
  by_cases h : a=b <;> by_cases hc : cs.length=n <;>
    simp [lengthPart,hc,vacuum_D s t _ _ (Fin.succ_ne_zero _),h]

theorem seed_B_nonzero {K : Type*} [Field K] (s t : K) (n : ℕ) (a : Fin 2)
    (h : exchange s t 0 a.succ≠0) (hb : distinctWeight s t≠0) :
    entry s t 0 a.succ (seed (n+1))≠0 := by
  intro zero
  have H := congrFun zero (a.succ::List.replicate n 0)
  rw [show seed (A:=K) (n+1)=lengthPart (n+1) vacuum from rfl,entry_lengthPart] at H
  simp [lengthPart,vacuum_B_witness _ _ _ (Fin.succ_ne_zero _),h,hb] at H

end Baxter.XYZ.Honeycomb.Bethe
