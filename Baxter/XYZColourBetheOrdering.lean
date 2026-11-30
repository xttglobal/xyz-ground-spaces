/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheExchange
import Baxter.XYZColourBetheSector

/-! Normal ordering against the fixed-length vacuum. The terminal
rapidities are kept explicit, so no linear independence of Bethe vectors
is required. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
variable {K : Type*} [Field K]

abbrev Rapidities (K : Type*) := List (K × Fin 2)

def creationWord (s : K) (n : ℕ) : Rapidities K → Wave K
  | [] => seed n
  | (v,b)::xs => create s v b (creationWord s n xs)

def regularOrder (s u : K) : Rapidities K → Prop
  | [] => True
  | (v,_)::xs => u≠0 ∧ v≠0 ∧ distinctWeight s (u/v)≠0 ∧ distinctWeight s (v/u)≠0 ∧
      regularOrder s u xs ∧ regularOrder s v xs

def orderA (s : K) (n : ℕ) (H : K → K) (u : K) : Rapidities K → Wave K
  | [] => (H u*equalWeight s u^n) • seed n
  | (v,b)::xs => (distinctWeight s (v/u))⁻¹ •
      (equalWeight s (v/u) • create s v b (orderA s n H u xs)-
        exchange s (v/u) 0 b.succ • create s u b (orderA s n H v xs))

def orderD (s : K) (n : ℕ) (H : K → K) (u : K) (a b : Fin 2) : Rapidities K → Wave K
  | [] => if a=b then (H u*distinctWeight s u^n) • seed n else 0
  | (v,c)::xs => (distinctWeight s (u/v))⁻¹ •
      (straight s (u/v) b.succ c.succ • create s v c (orderD s n H u a b xs)+
       exchange s (u/v) c.succ b.succ • create s v b (orderD s n H u a c xs)-
       exchange s (u/v) a.succ 0 • create s u b (orderD s n H v a c xs))

theorem orderA_actual (s : K) (n : ℕ) (u : K) (xs : Rapidities K) (h : regularOrder s u xs) :
    diagonal s u (creationWord s n xs)=orderA s n (fun _ => 1) u xs := by
  induction xs generalizing u with
  | nil => simpa [creationWord,orderA] using seed_A s u n
  | cons v xs ih =>
    obtain ⟨v,b⟩ := v
    obtain ⟨hu,_,_,ne,ru,rv⟩ := h
    have E := congrArg (fun T : Module.End K (Wave K) => T (creationWord s n xs)) (diagonal_create s u v hu b)
    change distinctWeight s (v/u) • diagonal s u (create s v b (creationWord s n xs))=
      equalWeight s (v/u) • create s v b (diagonal s u (creationWord s n xs))-
      exchange s (v/u) 0 b.succ • create s u b (diagonal s v (creationWord s n xs)) at E
    rw [ih _ ru,ih _ rv] at E
    change _=(distinctWeight s (v/u))⁻¹ • _
    rw [←E,smul_smul,inv_mul_cancel₀ ne,one_smul]; rfl

theorem orderD_actual (s : K) (n : ℕ) (u : K) (a b : Fin 2) (xs : Rapidities K) (h : regularOrder s u xs) :
    lower s u a b (creationWord s n xs)=orderD s n (fun _ => 1) u a b xs := by
  induction xs generalizing u b with
  | nil => simpa [creationWord,orderD] using seed_D s u n a b
  | cons v xs ih =>
    obtain ⟨v,c⟩ := v
    obtain ⟨_,hv,ne,_,ru,rv⟩ := h
    have E := congrArg (fun T : Module.End K (Wave K) => T (creationWord s n xs)) (lower_create s u v hv a b c)
    change distinctWeight s (u/v) • lower s u a b (create s v c (creationWord s n xs))=
      straight s (u/v) b.succ c.succ • create s v c (lower s u a b (creationWord s n xs))+
      exchange s (u/v) c.succ b.succ • create s v b (lower s u a c (creationWord s n xs))-
      exchange s (u/v) a.succ 0 • create s u b (lower s v a c (creationWord s n xs)) at E
    rw [ih _ _ ru,ih _ _ ru,ih _ _ rv] at E
    change _=(distinctWeight s (u/v))⁻¹ • _
    rw [←E,smul_smul,inv_mul_cancel₀ ne,one_smul]; rfl

end Baxter.XYZ.Honeycomb.Bethe
