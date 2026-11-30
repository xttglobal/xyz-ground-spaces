/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourCrystal
import Baxter.XYZPhysicalBalancedSector

noncomputable section
open Matrix
namespace Baxter.XYZ.Honeycomb

/-- The three ordered words for a strip whose width is divisible by three. -/
def phaseWord (k : ℕ) (a : Fin 3) (i : ZMod (3*k)) : Fin 3 :=
  a+(ZMod.finEquiv 3).symm (ZMod.castHom (dvd_mul_right 3 k) (ZMod 3) i)

@[simp] theorem phaseWord_origin (k : ℕ) (a : Fin 3) : phaseWord k a 0=a := by
  simp [phaseWord]

theorem phaseWord_step (k : ℕ) (a : Fin 3) (i : ZMod (3*k)) :
    phaseWord k a (i+1)=phaseWord k a i+1 := by simp [phaseWord,add_assoc]

theorem phaseWord_unique (k : ℕ) [NeZero (3*k)] (v : BoundaryRow (3*k))
    (h : ∀ i,v (i+1)=v i+1) : v=phaseWord k (v 0) := by
  have hnat (n : ℕ) : v (n:ZMod (3*k))=phaseWord k (v 0) (n:ZMod (3*k)) := by
    induction n with
    | zero => simp
    | succ n ih => simpa only [Nat.cast_succ,h,phaseWord_step] using congrArg (·+1) ih
  funext i
  simpa only [ZMod.natCast_zmod_val] using hnat i.val

theorem phaseWord_balanced (k : ℕ) [NeZero (3*k)] (a d : Fin 3) :
    rowMultiplicity (phaseWord k a) d=k := by
  let v := phaseWord k a
  have eqd (c : Fin 3) : rowMultiplicity v (c+1)=rowMultiplicity v c := by
    unfold rowMultiplicity
    rw [←Equiv.sum_comp (Equiv.addRight (1:ZMod (3*k))) (fun i => if v i=c+1 then 1 else 0)]
    simp [v,phaseWord_step]
  have const (c : Fin 3) : rowMultiplicity v c=rowMultiplicity v 0 := by
    fin_cases c
    · rfl
    · exact eqd 0
    · exact (eqd 1).trans (eqd 0)
  have sum : (∑ c,rowMultiplicity v c)=3*k := by
    unfold rowMultiplicity
    rw [Finset.sum_comm]
    simp [ZMod.card]
  simp only [const,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  change rowMultiplicity v d=k
  rw [const]
  omega

/-- Along a crystalline incoming word exactly the preceding ordered word
survives, with unit weight. Every other incoming word gives a zero row. -/
theorem crystal_phase_entry (k : ℕ) [NeZero (3*k)] (v w : BoundaryRow (3*k)) :
    crystalTransfer (3*k) 0 v w=
      if v=phaseWord k (v 0) ∧ w=phaseWord k (v 0-1) then 1 else 0 := by
  rw [crystal_zero]
  congr 1
  apply propext
  constructor
  · rintro ⟨h,h'⟩
    have e := phaseWord_unique k v h
    refine ⟨e,funext fun i => ?_⟩
    have q := congrFun e i
    change v i=v 0+_ at q
    unfold phaseWord
    rw [h' i] at q
    calc
      w i = (w i+1)-1 := by abel
      _ = _ := by rw [q]; abel
  · rintro ⟨e,e'⟩
    constructor
    · intro i
      exact (congrFun e (i+1)).trans ((phaseWord_step k _ i).trans (congrArg (·+1) (congrFun e i).symm))
    · intro i
      rw [congrFun e i,congrFun e' i]
      unfold phaseWord
      abel

/-- The real eigenvectors with eigenvalue one at the crystalline endpoint
are precisely the scalar multiples of the indicator of its three ordered rows. -/
theorem crystal_fixed (k : ℕ) [NeZero (3*k)] (f : BoundaryRow (3*k) → ℝ)
    (h : crystalTransfer (3*k) 0 *ᵥ f=f) :
    ∃ c : ℝ,∀ v,f v=if v=phaseWord k (v 0) then c else 0 := by
  classical
  have step (a : Fin 3) : f (phaseWord k (a-1))=f (phaseWord k a) := by
    have e := congrFun h (phaseWord k a)
    simpa [Matrix.mulVec,dotProduct,crystal_phase_entry,ite_mul] using e
  have all (a : Fin 3) : f (phaseWord k a)=f (phaseWord k 0) := by
    fin_cases a
    · rfl
    · exact (step 1).symm
    · exact step 0
  refine ⟨f (phaseWord k 0),fun v => ?_⟩
  by_cases hc : v=phaseWord k (v 0)
  · exact (congrArg f hc).trans ((all _).trans (if_pos hc).symm)
  · have e := congrFun h v
    simpa [Matrix.mulVec,dotProduct,crystal_phase_entry,hc] using e.symm

end Baxter.XYZ.Honeycomb

