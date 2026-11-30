/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheRTT

/-! Highest-weight and one-particle wave functions for the polynomial
three-colour monodromy. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe

variable {A : Type*} [CommRing A]

def vacuum : Wave A
  | [] => 1
  | c::cs => if c=0 then vacuum cs else 0

def equalWeight (s t : A) := t^6-s^6
def distinctWeight (s t : A) := s^3*(t^6-1)

theorem entry_vacuum_cons (s t : A) (a b c : Fin 3) (cs : List (Fin 3)) :
    entry s t a b vacuum (c::cs)=
      (if c=0 then straight s t a c*entry s t a b vacuum cs else 0)+
      (if a=0 then exchange s t a c*entry s t c b vacuum cs else 0) := by
  change applyVertex s t a c (fun p j => sweep s t p cs (fun q ws => if q=b then vacuum (j::ws) else 0))=_
  have de (p j : Fin 3) : sweep s t p cs (fun q ws => if q=b then vacuum (j::ws) else 0)=
      if j=0 then entry s t p b vacuum cs else 0 := by
    by_cases hj : j=0
    · simp [vacuum,hj,entry]
    · simp [vacuum,hj,sweep_zero]
  simp only [applyVertex,de,mul_ite,mul_zero]

theorem vacuum_D (s t : A) (a b : Fin 3) (ha : a≠0) (cs : List (Fin 3)) :
    entry s t a b vacuum cs=if a=b then distinctWeight s t ^ cs.length*vacuum cs else 0 := by
  induction cs with
  | nil => simp [entry,sweep,vacuum]
  | cons c cs ih =>
    rw [entry_vacuum_cons,if_neg ha,add_zero,ih]
    by_cases hc : c=0
    · subst c
      simp only [straight,distinctWeight,if_neg ha,vacuum,List.length_cons,pow_succ]
      split_ifs <;> ring
    · simp [hc,vacuum]

theorem vacuum_A (s t : A) (cs : List (Fin 3)) :
    entry s t 0 0 vacuum cs=equalWeight s t ^ cs.length*vacuum cs := by
  induction cs with
  | nil => simp [entry,sweep,vacuum]
  | cons c cs ih =>
    rw [entry_vacuum_cons]
    by_cases hc : c=0
    · simp [hc,straight,exchange,vacuum,ih,equalWeight,pow_succ]; ring
    · rw [vacuum_D s t c 0 hc]
      simp [hc,vacuum]

theorem vacuum_B_witness (s t : A) (c : Fin 3) (hc : c≠0) (n : ℕ) :
    entry s t 0 c vacuum (c::List.replicate n 0)=exchange s t 0 c*distinctWeight s t^n := by
  rw [entry_vacuum_cons,if_neg hc,zero_add,if_pos rfl,vacuum_D s t c c hc,if_pos rfl,List.length_replicate]
  have vr (m : ℕ) : vacuum (A:=A) (List.replicate m 0)=1 := by induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ,vacuum,ih]
  rw [vr,mul_one]

end Baxter.XYZ.Honeycomb.Bethe
