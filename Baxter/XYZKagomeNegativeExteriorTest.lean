/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeNegativeJacobian
import Baxter.XYZKagomeExterior

/-! Direct exterior-coefficient version of the six-permutation
Jacobian test, keeping the signed deletion basis of the physical complex. -/
noncomputable section
namespace Baxter.XYZ
open LocalKoszul Cech

variable {k x y : ℕ} (index : Fin k ≃ (Cell x y × Bool) × Bool)

def signedCoordinate (a : ExteriorArray k ℂ) (S : Finset (Fin k)) (i : Fin k) : ℂ :=
  if i∈S then 0 else insertionSign S i*a (insert i S)

def deletionVector (a : ExteriorArray k ℂ) (S : Finset (Fin k)) (u : Cell x y × Bool) : RowPair :=
  (signedCoordinate a S (index.symm (u,false)),signedCoordinate a S (index.symm (u,true)))

def parityCoordinate (v : RowPair) (p : Bool) : ℂ := if p then v.2 else v.1

theorem deletion_read (a : ExteriorArray k ℂ) (S : Finset (Fin k)) (i : Fin k) :
    parityCoordinate (deletionVector index a S (index i).1) (index i).2=signedCoordinate a S i := by
  generalize h : index i=t
  obtain ⟨⟨u,b⟩,p⟩ := t
  have E := (index.symm_apply_apply i).symm
  rw [h] at E
  cases p <;> simp [parityCoordinate,deletionVector,E]

private theorem common_zero_iff [NeZero x] [NeZero y] (z s : ℂ) (hs : s≠0) (hz : 1-z^2≠0)
    (c : Edge x y → Fin 3) (l : (Cell x y × Bool) → RowPair)
    (h : ∀ π e,fullJacobianFunctional z s c π e l=0) (a b : Cell x y × Bool) (p : Bool) :
    parityCoordinate (l a) p=0 ↔ parityCoordinate (l b) p=0 := by
  have rel (e : Edge x y) : l (e.1,false)= -l (whiteEnd e,true) :=
    eq_neg_of_add_eq_zero_left ((full_common_jacobian hs hz c l).mp h e)
  have white (u : Cell x y) : l (u,true)=l (0,true) := by
    apply white_assignment_constant_of_neighbours (fun b => l (b,true)) _ u
    intro b
    exact ⟨neg_injective ((rel (b,0)).symm.trans (rel (b,1))),
      neg_injective ((rel (b,1)).symm.trans (rel (b,2)))⟩
  have black (u : Cell x y) : l (u,false)= -l (0,true) := (rel (u,0)).trans (congrArg Neg.neg (white _))
  obtain ⟨u,i⟩ := a
  obtain ⟨w,j⟩ := b
  cases i <;> cases j <;> cases p <;> simp [parityCoordinate,black,white]

/-- An alternating array with at least three exterior slots that
satisfies all six physical Jacobians vanishes in that exterior degree. -/
theorem signed_exterior_vanish [NeZero x] [NeZero y] (z s : ℂ) (hs : s≠0) (hz : 1-z^2≠0)
    (c : Edge x y → Fin 3) (a : ExteriorArray k ℂ) (m : ℕ) (hm : 2<m)
    (H : ∀ S : Finset (Fin k),S.card+1=m → ∀ π e,fullJacobianFunctional z s c π e (deletionVector index a S)=0)
    (S : Finset (Fin k)) (hS : S.card=m) : a S=0 := by
  have card : (Finset.univ : Finset Bool).card<S.card := by simpa [hS] using hm
  obtain ⟨i,hi,j,hj,ne,par⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to card
    (f:=fun x : Fin k => (index x).2) (fun _ _ => Finset.mem_univ _)
  let T := S.erase i
  have hT : T.card+1=m := (Finset.card_erase_add_one hi).trans hS
  have je : j∈T := Finset.mem_erase.mpr ⟨ne.symm,hj⟩
  have ie : i∉T := Finset.notMem_erase i S
  have zero : parityCoordinate (deletionVector index a T (index j).1) (index j).2=0 := by
    rw [deletion_read,signedCoordinate,if_pos je]
  have eq := (common_zero_iff z s hs hz c _ (H T hT) (index i).1 (index j).1 (index i).2).mpr
    (by rwa [par])
  rw [deletion_read,signedCoordinate,if_neg ie,show insert i T=S from Finset.insert_erase hi] at eq
  exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ (by norm_num))

end Baxter.XYZ
