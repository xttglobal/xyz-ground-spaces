/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCechCellRings
import Mathlib.RingTheory.Localization.Away.Basic

/-! Principal localization of the concrete Laurent chart rings obtained
by intersecting cubical cover cells with a simultaneous spin chart. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {G : Type*} [AddCommGroup G]

def characterInclusion {P Q : AddSubmonoid G} (h : P≤Q) :
    AddMonoidAlgebra ℂ P →+* AddMonoidAlgebra ℂ Q :=
  AddMonoidAlgebra.mapDomainRingHom ℂ (AddSubmonoid.inclusion h)

private theorem inclusion_single {P Q : AddSubmonoid G} (h : P≤Q) (a : P) (r : ℂ) :
    characterInclusion h (AddMonoidAlgebra.single a r)=AddMonoidAlgebra.single (AddSubmonoid.inclusion h a) r := by
  simp [characterInclusion]

/-- All exponents can be cleared with a power of the indicated
denominator, giving the ordinary universal ring localization. -/
theorem character_localization {P Q : AddSubmonoid G} (h : P≤Q) (a : P) (inv : -a.val∈Q)
    (clear : ∀ q : Q,∃ m : ℕ,q.val+m • a.val∈P) :
    letI := (characterInclusion h).toAlgebra
    IsLocalization.Away (AddMonoidAlgebra.single a (1:ℂ)) (AddMonoidAlgebra ℂ Q) := by
  let F := characterInclusion h
  letI := F.toAlgebra
  let A := AddMonoidAlgebra.single a (1:ℂ)
  let b := AddSubmonoid.inclusion h a
  have fA : F A=AddMonoidAlgebra.single b 1 := inclusion_single h a 1
  apply IsLocalization.Away.mk
  · change IsUnit (F A)
    rw [fA]
    apply IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (⟨-a.val,inv⟩ : Q) 1)
    rw [AddMonoidAlgebra.single_mul_single,one_mul,show b+(⟨-a.val,inv⟩ : Q)=0 from Subtype.ext (add_neg_cancel _)]
    rfl
  · intro f
    change ∃ (m : ℕ) (p : AddMonoidAlgebra ℂ P),f*(F A)^m=F p
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0,0,by simp⟩
    | add f g hf hg =>
      obtain ⟨m,p,hp⟩ := hf
      obtain ⟨n,q,hq⟩ := hg
      refine ⟨m+n,p*A^n+q*A^m,?_⟩
      rw [map_add,map_mul,map_mul,map_pow,map_pow,←hp,←hq,pow_add]
      ring
    | single q r =>
      obtain ⟨m,hm⟩ := clear q
      refine ⟨m,AddMonoidAlgebra.single (⟨q.val+m • a.val,hm⟩ : P) r,?_⟩
      rw [fA,AddMonoidAlgebra.single_pow,one_pow,AddMonoidAlgebra.single_mul_single,mul_one,inclusion_single]
      rfl
  · intro x y eq
    have inj : Function.Injective F := AddMonoidAlgebra.mapDomain_injective
      (f:=AddSubmonoid.inclusion h) (fun p q eq => Subtype.ext (congrArg (fun z : Q => z.val) eq))
    exact ⟨0,by rw [inj eq]⟩

variable {n : ℕ}

def principalCell (s : Bool) (c : Fin n → Option Bool) (i : Fin n) : Option Bool :=
  if c i=some (!s) then none else c i

def principalCharacter (s : Bool) (c : Fin n → Option Bool) (i : Fin n) : ℤ :=
  (s.toNat:ℤ) - if c i=some true then 1 else 0

private theorem cell_inclusion (s : Bool) (c : Fin n → Option Bool) :
    cellSemigroup c ≤ cellSemigroup (principalCell s c) := by
  intro a ha i
  have hi := ha i
  cases h : c i with
  | none => simp [principalCell,h]
  | some b => cases s <;> cases b <;> simp_all [principalCell]

def cellDenominator (s : Bool) (c : Fin n → Option Bool) : cellSemigroup c :=
  ⟨principalCharacter s c,fun i => by cases h : c i with
    | none => simp
    | some b => cases s <;> cases b <;> simp [h,principalCharacter]⟩

theorem affine_cell_localization (s : Bool) (c : Fin n → Option Bool) :
    letI := (characterInclusion (cell_inclusion s c)).toAlgebra
    IsLocalization.Away (AddMonoidAlgebra.single (cellDenominator s c) (1:ℂ)) (cellRing (principalCell s c)) := by
  apply character_localization (cell_inclusion s c) (cellDenominator s c)
  · intro i
    cases h : c i with
    | none => simp [principalCell,h]
    | some b => cases s <;> cases b <;> simp [principalCell,h,cellDenominator,principalCharacter]
  · intro q
    let m := Finset.univ.sup (fun i : Fin n => (q.val i).natAbs)
    refine ⟨m,fun i => ?_⟩
    have bound : (q.val i).natAbs ≤ m := Finset.le_sup (f:=fun j : Fin n => (q.val j).natAbs) (Finset.mem_univ i)
    have pos := q.property i
    cases h : c i with
    | none => simp
    | some b =>
      cases b <;> cases s <;> simp [principalCell,cellDenominator,principalCharacter,h] at pos ⊢ <;> omega

end Baxter.XYZ.Cech
