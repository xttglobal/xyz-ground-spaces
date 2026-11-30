/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheSpectators

/-! Adding zero-colour sites multiplies a terminal contribution by a
known power of its spectral ratio. The factor over the whole packet of
rapidities is independent of the terminal label. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe

variable {K : Type*} [Field K]

def packet (w : K → K) (u : K) (xs : Rapidities K) : K := w u*(xs.map (fun p => w p.1)).prod

def nonzeroPacket (w : K → K) (u : K) (xs : Rapidities K) : Prop :=
  w u≠0 ∧ ∀ p∈xs,w p.1≠0

theorem nonzeroPacket_cons {w : K → K} {u v : K} {b : Fin 2} {xs : Rapidities K}
    (h : nonzeroPacket w u ((v,b)::xs)) : nonzeroPacket w u xs ∧ nonzeroPacket w v xs := by
  have rest (p) (hp : p∈xs) := h.2 p (List.mem_cons_of_mem _ hp)
  exact ⟨⟨h.1,rest⟩,h.2 _ List.mem_cons_self,rest⟩

theorem inspect_orderA (s : K) (m n : ℕ) (h : K → K) (u : K) (xs : Rapidities K)
    (nz : nonzeroPacket (distinctWeight s) u xs) :
    inspect false m (orderA s (n+m) h u xs)=packet (distinctWeight s) u xs ^ m •
      orderA s n (fun z => h z*(equalWeight s z/distinctWeight s z)^m) u xs := by
  induction xs generalizing u with
  | nil =>
    simp only [orderA,packet,List.map_nil,List.prod_nil,mul_one,map_smul,inspect_seed,smul_smul,pow_add,div_pow]
    congr 1
    field_simp [nz.1]
  | cons v xs ih =>
    obtain ⟨v,b⟩ := v
    obtain ⟨nu,nv⟩ := nonzeroPacket_cons nz
    simp only [orderA,map_smul,map_sub,inspect_create,ih u nu,ih v nv,spectatorWeight,Bool.false_eq_true,if_false,
      packet,List.map_cons,List.prod_cons,mul_pow]
    module

theorem inspect_orderD (s : K) (m n : ℕ) (h : K → K) (u : K) (a b : Fin 2) (xs : Rapidities K)
    (nz : nonzeroPacket (equalWeight s) u xs) :
    inspect true m (orderD s (n+m) h u a b xs)=packet (equalWeight s) u xs ^ m •
      orderD s n (fun z => h z*(distinctWeight s z/equalWeight s z)^m) u a b xs := by
  induction xs generalizing u b with
  | nil =>
    by_cases he : a=b
    · simp only [orderD,if_pos he,packet,List.map_nil,List.prod_nil,mul_one,map_smul,inspect_seed,smul_smul,pow_add,div_pow]
      congr 1
      field_simp [nz.1]
    · simp [orderD,he]
  | cons v xs ih =>
    obtain ⟨v,c⟩ := v
    obtain ⟨nu,nv⟩ := nonzeroPacket_cons nz
    simp only [orderD,map_smul,map_sub,map_add,inspect_create,ih u b nu,ih u c nu,ih v c nv,spectatorWeight,ite_true,
      packet,List.map_cons,List.prod_cons,mul_pow]
    module

end Baxter.XYZ.Honeycomb.Bethe
