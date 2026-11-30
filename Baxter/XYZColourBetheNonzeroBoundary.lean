/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheNonzeroCrystal
import Baxter.XYZColourCrystalPhase
import Baxter.XYZColourBethePeriodic

noncomputable section
open Fin.NatCast
namespace Baxter.XYZ.Honeycomb.Bethe

@[simp] theorem length_crystalWord (m : ℕ) : (crystalWord m).length=3*m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [crystalWord,ih,Nat.mul_succ]

private theorem crystal_get (m i : ℕ) (hi : i<(crystalWord m).length) :
    (crystalWord m)[i]=(i:Fin 3) := by
  induction m generalizing i with
  | zero => simp [crystalWord] at hi
  | succ m ih =>
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        cases i with
        | zero => rfl
        | succ i =>
          have h : i<(crystalWord m).length := by simpa only [crystalWord,List.length_cons,Nat.succ_lt_succ_iff] using hi
          change (crystalWord m)[i]'h=_
          rw [ih i]
          apply Fin.ext
          simp only [Fin.val_natCast]
          omega

private theorem finEquiv_cast (n : ℕ) [NeZero n] (i : ℕ) :
    ZMod.finEquiv n (i:Fin n)=(i:ZMod n) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

theorem phaseWord_list (m : ℕ) [NeZero (3*m)] :
    List.ofFn (phaseWord m 0 ∘ ZMod.finEquiv (3*m))=crystalWord m := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    rw [List.getElem_ofFn,crystal_get m i h₂]
    let j : Fin (3*m) := ⟨i,by simpa using h₁⟩
    change phaseWord m 0 (ZMod.finEquiv (3*m) j)=(i:Fin 3)
    have e : ZMod.finEquiv (3*m) j=(i:ZMod (3*m)) := by
      rw [←show (i:Fin (3*m))=j from Fin.cast_val_eq_self j,finEquiv_cast]
    simp only [e,phaseWord,map_natCast,zero_add]
    rfl

theorem readWave_phaseWord {A : Type*} [CommRing A] (m : ℕ) [NeZero (3*m)] (f : Wave A) :
    readWave f (phaseWord m 0)=f (crystalWord m) := by
  rw [readWave,phaseWord_list]

end Baxter.XYZ.Honeycomb.Bethe
