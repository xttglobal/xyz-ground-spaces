/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechResidue
import Baxter.XYZKoszulTensor
import Baxter.XYZSpaces

/-! The two physical trilinear sections acting in top Čech cohomology. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Insert a physical triple at its three face sites, keeping all spectator
bits in place. -/
def insertFace (f : Face J) (j : Triple) (b : J → Bool) (i : J) : Bool :=
  if i = f 0 then j.1 else if i = f 1 then j.2.1 else if i = f 2 then j.2.2 else b i

omit [Fintype J] in
theorem split_insertFace (f : Face J) (j : Triple) (b : J → Bool) :
    split f (insertFace f j b) = (j,fun i => b i.val) := by
  have h10 : f 1 ≠ f 0 := f.injective.ne (by decide)
  have h20 : f 2 ≠ f 0 := f.injective.ne (by decide)
  have h21 : f 2 ≠ f 1 := f.injective.ne (by decide)
  apply Prod.ext
  · simp [split_apply,insertFace,h10,h20,h21]
  · funext i
    have hi (k) : i.val ≠ f k := fun h => i.property ⟨k,h.symm⟩
    simp [split_apply,insertFace,hi]

def addFace (f : Face J) (S : J → Bool) : J → Bool := insertFace f (true,true,true) S
def faceExponent (f : Face J) (j : Triple) (i : J) : ℤ :=
  if insertFace f j (fun _ => false) i then 1 else 0

omit [Fintype J] in
private theorem twist_bound (f : Face J) (S : J → Bool) (hS : ∀ k, S (f k) = false)
    (j : Triple) (i : J) :
    0 ≤ faceExponent f j i ∧ spinDegree (addFace f S) i + faceExponent f j i ≤ spinDegree S i := by
  rcases j with ⟨a,b,c⟩
  by_cases h₀ : i = f 0
  · subst i; cases a <;> simp [faceExponent,addFace,insertFace,spinDegree,hS]
  by_cases h₁ : i = f 1
  · subst i; cases b <;> simp [faceExponent,addFace,insertFace,spinDegree,hS,h₀]
  by_cases h₂ : i = f 2
  · subst i; cases c <;> simp [faceExponent,addFace,insertFace,spinDegree,hS,h₀,h₁]
  simp [faceExponent,addFace,insertFace,h₀,h₁,h₂,spinDegree]

def withTriple (f : Face J) (S : J → Bool) (j : Triple) (b : SpinWords S) :
    SpinWords (addFace f S) := by
  refine ⟨insertFace f j b.val,?_⟩
  intro i hi
  simp only [addFace,insertFace] at hi ⊢
  split_ifs at hi ⊢; simp_all [b.property]

omit [Fintype J] in
theorem exponents_subtract (f : Face J) (S : J → Bool) (hS : ∀ k, S (f k) = false)
    (j : Triple) (b : SpinWords S) :
    exponent b.val - faceExponent f j = exponent (withTriple f S j b).val := by
  funext i
  rcases j with ⟨a,c,d⟩
  by_cases h₀ : i = f 0
  · subst i; cases a <;> simp [exponent,faceExponent,withTriple,insertFace,b.property _ (hS 0)]
  by_cases h₁ : i = f 1
  · subst i; cases c <;> simp [exponent,faceExponent,withTriple,insertFace,b.property _ (hS 1),h₀]
  by_cases h₂ : i = f 2
  · subst i; cases d <;> simp [exponent,faceExponent,withTriple,insertFace,b.property _ (hS 2),h₀,h₁]
  simp [exponent,faceExponent,withTriple,insertFace,h₀,h₁,h₂]

/-- The Čech cohomology map induced by the two trilinear polynomials, including
the sign and exchange of labels from the two-generator exterior differential. -/
def faceKoszul (z : ℂ) (f : Face J) (S : J → Bool) (hS : ∀ k, S (f k) = false) :
    Top (spinDegree (addFace f S)) →ₗ[ℂ] (Bool → Top (spinDegree S)) :=
  LinearMap.pi (fun p => ∑ j : Triple, KoszulTensor.coefficient z p j •
    multiplyTop _ _ (faceExponent f j) (twist_bound f S hS j))

/-- In Laurent-residue coordinates the induced map is precisely contraction
by the two XYZ parity rows, holding every spectator spin fixed. -/
theorem faceKoszul_coordinates (z : ℂ) (f : Face J) (S : J → Bool)
    (hS : ∀ k, S (f k) = false) (v : Top (spinDegree (addFace f S))) (p : Bool) (b : SpinWords S) :
    spinCoordinates S (faceKoszul z f S hS v p) b =
      KoszulTensor.contract z ℂ (fun j => spinCoordinates (addFace f S) v (withTriple f S j b)) p := by
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ v
  simp [faceKoszul,KoszulTensor.contract_apply,LinearMap.sum_apply,Finset.sum_apply,
    multiplyTop_mk,spinCoordinates_mk,translate_coeff,exponents_subtract f S hS]

/-- Forgetting the three spin bits that occupy a newly doubled white restores
a valid word on the remaining doubles. -/
def forgetTriple (f : Face J) (S : J → Bool) (a : SpinWords (addFace f S)) : SpinWords S := by
  refine ⟨insertFace f (false,false,false) a.val,?_⟩
  intro i hi
  by_cases h₀ : i = f 0
  · simp [insertFace,h₀]
  by_cases h₁ : i = f 1
  · simp [insertFace,h₁]
  by_cases h₂ : i = f 2
  · simp [insertFace,h₂]
  simp [insertFace,h₀,h₁,h₂]
  exact a.property _ (by simp [addFace,insertFace,h₀,h₁,h₂,hi])

omit [Fintype J] in
theorem forget_insert (f : Face J) (S : J → Bool) (hS : ∀ k, S (f k) = false)
    (j : Triple) (b : SpinWords S) :
    forgetTriple f S (withTriple f S j b) = b := by
  apply Subtype.ext
  funext i
  change insertFace f (false,false,false) (insertFace f j b.val) i = b.val i
  by_cases h₀ : i = f 0
  · subst i; simp [insertFace,b.property _ (hS 0)]
  by_cases h₁ : i = f 1
  · subst i; simp [insertFace,h₀,b.property _ (hS 1)]
  by_cases h₂ : i = f 2
  · subst i; simp [insertFace,h₀,h₁,b.property _ (hS 2)]
  simp [insertFace,h₀,h₁,h₂]

/-- The geometric multiplication map on Čech cokernels is onto, by the same
two pivot words as the local physical Koszul row. -/
theorem faceKoszul_onto (z : ℂ) (f : Face J) (S : J → Bool) (hS : ∀ k, S (f k) = false) :
    Function.Surjective (faceKoszul z f S hS) := by
  intro B
  let A (a : SpinWords (addFace f S)) :=
    KoszulTensor.liftRows (fun p => spinCoordinates S (B p) (forgetTriple f S a)) ((split f a.val).1)
  refine ⟨(spinCoordinates _).symm A,?_⟩
  funext p
  apply (spinCoordinates S).injective
  funext b
  rw [faceKoszul_coordinates]
  have h (j : Triple) : A (withTriple f S j b) =
      KoszulTensor.liftRows (fun p => spinCoordinates S (B p) b) j := by
    unfold A
    rw [forget_insert f S hS]
    change KoszulTensor.liftRows _ ((split f (insertFace f j b.val)).1) = _
    rw [split_insertFace]
  simpa only [LinearEquiv.apply_symm_apply,h] using
    congrFun (KoszulTensor.contract_liftRows z (fun p => spinCoordinates S (B p) b)) p

end Baxter.XYZ.Cech
