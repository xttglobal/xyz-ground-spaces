/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheTerminal
import Baxter.XYZColourBetheOneRoot

/-! Explicit remaining terms for the first marked rapidity. Each one
uses only the wanted auxiliary transfer on the suffix of the root list. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe

variable {K : Type*} [Field K]

noncomputable def mark (v u : K) : K := by classical exact if u=v then 1 else 0

def clean (u : K) (xs : Rapidities K) := ∀ p∈xs,p.1≠u

def wantedA (s u : K) (xs : Rapidities K) :=
  (xs.map (fun p => equalWeight s (p.1/u)/distinctWeight s (p.1/u))).prod

def wantedD (s : K) (n : ℕ) (u : K) (a b : Fin 2) : Rapidities K → Wave K
  | [] => if a=b then seed n else 0
  | (v,c)::xs => (distinctWeight s (u/v))⁻¹ •
    (straight s (u/v) b.succ c.succ • create s v c (wantedD s n u a b xs)+
      exchange s (u/v) c.succ b.succ • create s v b (wantedD s n u a c xs))

theorem markedA_off (s : K) (n : ℕ) (v u : K) (xs : Rapidities K) (hu : u≠v) (h : clean v xs) :
    orderA s n (mark v) u xs=0 := by
  classical
  have eq := orderA_congr s n u (mark v) 0 xs (by simp [mark,hu]) (fun p hp => by simp [mark,h p hp])
  exact eq.trans ((terminalA s n u xs).map_zero)

theorem markedD_off (s : K) (n : ℕ) (v u : K) (a b : Fin 2) (xs : Rapidities K) (hu : u≠v) (h : clean v xs) :
    orderD s n (mark v) u a b xs=0 := by
  classical
  have eq := orderD_congr s n u a b (mark v) 0 xs (by simp [mark,hu]) (fun p hp => by simp [mark,h p hp])
  exact eq.trans ((terminalD s n u a b xs).map_zero)

theorem markedA_own (s : K) (n : ℕ) (u : K) (xs : Rapidities K) (h : clean u xs) :
    orderA s n (mark u) u xs=(equalWeight s u^n*wantedA s u xs) • creationWord s n xs := by
  classical
  induction xs with
  | nil => simp [orderA,mark,wantedA,creationWord]
  | cons v xs ih =>
    obtain ⟨v,c⟩ := v
    have hv : v≠u := h _ List.mem_cons_self
    have rest : clean u xs := fun p hp => h p (List.mem_cons_of_mem _ hp)
    simp only [orderA,ih rest,markedA_off s n u v xs hv rest,map_zero,smul_zero,sub_zero,map_smul,
      smul_smul,wantedA,List.map_cons,List.prod_cons,creationWord]
    congr 1
    ring

theorem markedD_own (s : K) (n : ℕ) (u : K) (a b : Fin 2) (xs : Rapidities K) (h : clean u xs) :
    orderD s n (mark u) u a b xs=distinctWeight s u^n • wantedD s n u a b xs := by
  classical
  induction xs generalizing b with
  | nil => by_cases he : a=b <;> simp [orderD,mark,wantedD,he]
  | cons v xs ih =>
    obtain ⟨v,c⟩ := v
    have hv : v≠u := h _ List.mem_cons_self
    have rest : clean u xs := fun p hp => h p (List.mem_cons_of_mem _ hp)
    simp only [orderD,ih b rest,ih c rest,markedD_off s n u v a c xs hv rest,map_zero,smul_zero,sub_zero,
      map_smul,wantedD]
    module

theorem markedA_first (s : K) (n : ℕ) (u v : K) (c : Fin 2) (xs : Rapidities K) (hu : u≠v) (h : clean v xs) :
    orderA s n (mark v) u ((v,c)::xs)=
      -(exchange s (v/u) 0 c.succ/distinctWeight s (v/u)*equalWeight s v^n*wantedA s v xs) •
        create s u c (creationWord s n xs) := by
  rw [orderA,markedA_off s n v u xs hu h,markedA_own s n v xs h,map_zero,smul_zero,zero_sub,map_smul]
  module

theorem markedD_first (s : K) (n : ℕ) (u v : K) (a b c : Fin 2) (xs : Rapidities K) (hu : u≠v) (h : clean v xs) :
    orderD s n (mark v) u a b ((v,c)::xs)=
      -(exchange s (u/v) a.succ 0/distinctWeight s (u/v)*distinctWeight s v^n) •
        create s u b (wantedD s n v a c xs) := by
  rw [orderD,markedD_off s n v u a b xs hu h,markedD_off s n v u a c xs hu h,markedD_own s n v a c xs h]
  simp only [map_zero,smul_zero,add_zero,zero_sub,map_smul]
  module

end Baxter.XYZ.Honeycomb.Bethe
