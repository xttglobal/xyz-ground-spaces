/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKoszulTensor

noncomputable section
namespace Baxter.XYZ.KoszulTensor

variable {X : Type} [AddCommGroup X] [Module ℂ X]

/-- The two distinguished words in the explicitly split local row map. -/
def isPivot (j : Triple) : Prop := j = (true,false,false) ∨ j = (false,true,true)

instance (j : Triple) : Decidable (isPivot j) := inferInstanceAs (Decidable (_ ∨ _))

omit [Module ℂ X] in
theorem liftRows_outside (b : Bool → X) {j : Triple} (h : ¬isPivot j) : liftRows b j = 0 := by
  simp [liftRows,(not_or.mp h).1,(not_or.mp h).2]

/-- The contraction restricts to an isomorphism on the two pivot words.
This gives injectivity of a residual one-double class supported on them. -/
theorem recover_pivots (z : ℂ) (a : Triple → X) (h : ∀ j, ¬isPivot j → a j = 0) :
    liftRows (contract z X a) = a := by
  have h₀ : a (false,false,false) = 0 := h _ (by decide)
  have h₁ : a (false,false,true) = 0 := h _ (by decide)
  have h₂ : a (false,true,false) = 0 := h _ (by decide)
  have h₃ : a (true,false,true) = 0 := h _ (by decide)
  have h₄ : a (true,true,false) = 0 := h _ (by decide)
  have h₅ : a (true,true,true) = 0 := h _ (by decide)
  funext j
  rcases j with ⟨a',b,c⟩
  cases a' <;> cases b <;> cases c <;>
    simp [liftRows,contract_apply,Fintype.sum_prod_type,coefficient,rows,Bool.xor,h₀,h₁,h₂,h₃,h₄,h₅]

end Baxter.XYZ.KoszulTensor
