/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourPrimitiveLoops
import Mathlib.Data.List.Perm.Basic
import Mathlib.Logic.Relation

noncomputable section
namespace Baxter.XYZ.Honeycomb

def AdjacentSwap (u v : List CarryColour) : Prop :=
  ∃ r t a b,u=r++a::b::t ∧ v=r++b::a::t

theorem adjacentSwap_perm {u v} (h : AdjacentSwap u v) : u.Perm v := by
  obtain ⟨r,t,a,b,rfl,rfl⟩ := h
  exact (List.Perm.swap _ _ _).append_left r

theorem adjacentChain_perm {u v} (p : Relation.ReflTransGen AdjacentSwap u v) : u.Perm v := by
  induction p with
  | refl => exact .refl _
  | tail _ h ih => exact ih.trans (adjacentSwap_perm h)

theorem perm_adjacentChain {u v : List CarryColour} (p : u.Perm v) : Relation.ReflTransGen AdjacentSwap u v := by
  induction p with
  | nil => exact .refl
  | cons a _ ih =>
    apply Relation.ReflTransGen.lift (List.cons a) _ _ _ ih
    rintro u v ⟨r,t,b,c,rfl,rfl⟩
    exact ⟨a::r,t,b,c,rfl,rfl⟩
  | swap a b t => exact .single ⟨[],t,b,a,rfl,rfl⟩
  | trans _ _ h k => exact h.trans k

private theorem list_count_ofFn {n : ℕ} (v : Fin n → CarryColour) (a : CarryColour) :
    (List.ofFn v).count a=∑ i,if v i=a then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ]
    by_cases h : v 0=a <;> simp [h,ih,add_comm]

theorem cutWord_count {x : ℕ} [NeZero x] (v : BoundaryRow x) (a : CarryColour) :
    (cutWord v).count a=rowMultiplicity v a := by
  rw [cutWord,list_count_ofFn,rowMultiplicity]
  exact Equiv.sum_comp (ZMod.finEquiv x).toEquiv (fun i => if v i=a then 1 else 0)

theorem sector_permutation {x : ℕ} [NeZero x] (v w : BoundaryRow x)
    (eq : rowMultiplicity v=rowMultiplicity w) : (cutWord v).Perm (cutWord w) := by
  apply List.perm_iff_count.mpr
  intro a
  rw [cutWord_count,cutWord_count,eq]

end Baxter.XYZ.Honeycomb

