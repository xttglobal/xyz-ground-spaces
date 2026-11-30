/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZFace

/-! Uniqueness of an unordered projective completion at a pinned physical spin. -/
noncomputable section
namespace Baxter.XYZ

def spinorDet (a b : Spinor) := a false * b true - a true * b false

private def pairCoeffs (b c : Spinor) : Fin 3 → ℂ :=
  ![b false * c false, b false * c true + b true * c false, b true * c true]

/-- Homogeneous quadratic coefficients obtained by taking the two-by-two
minors of the pinned physical forbidden rows. -/
def pinCoeffs (z : ℂ) (a : Spinor) : Fin 3 → ℂ :=
  ![z * (a true)^2 - (a false)^2, (1-z^2)*a false*a true,
    z * (a false)^2 - (a true)^2]

private theorem pin_ne_zero (z : ℂ) (hz : z^2 ≠ 1) (a : Spinor) (ha : a ≠ 0) :
    ∃ i, pinCoeffs z a i ≠ 0 := by
  by_contra! h
  have h₀ := h 0
  have h₂ := h 2
  simp only [pinCoeffs, Matrix.cons_val] at h₀ h₂
  have hA : (1-z^2) * (a false)^2 = 0 := by linear_combination -h₀-z*h₂
  have hf := (mul_eq_zero.mp hA).resolve_left (sub_ne_zero.mpr hz.symm)
  have hA' : a false = 0 := by simpa using hf
  have hB : a true = 0 := by simpa [hA'] using h₂
  exact ha (funext (fun p => by cases p <;> assumption))

private theorem pair_ne_zero (b c : Spinor) (hb : b ≠ 0) (hc : c ≠ 0) :
    ∃ i, pairCoeffs b c i ≠ 0 := by
  by_contra! h
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  simp only [pairCoeffs, Matrix.cons_val] at h₀ h₁ h₂
  by_cases hbf : b false = 0
  · have hbt : b true ≠ 0 := fun h => hb (funext (fun p => by cases p <;> assumption))
    have hcf : c false = 0 := by simpa [hbf,hbt] using h₁
    have hct : c true = 0 := (mul_eq_zero.mp h₂).resolve_left hbt
    exact hc (funext (fun p => by cases p <;> assumption))
  · have hcf := (mul_eq_zero.mp h₀).resolve_left hbf
    have hct : c true = 0 := by simpa [hcf,hbf] using h₁
    exact hc (funext (fun p => by cases p <;> assumption))

private theorem pin_minors (z : ℂ) (a b c : Spinor) (h : Phase z a b c) (i j : Fin 3) :
    pinCoeffs z a i * pairCoeffs b c j = pinCoeffs z a j * pairCoeffs b c i := by
  obtain ⟨hf,hg⟩ := h
  unfold F at hf
  unfold G at hg
  have e01 : pinCoeffs z a 0 * pairCoeffs b c 1 =
      pinCoeffs z a 1 * pairCoeffs b c 0 := by
    simp [pinCoeffs,pairCoeffs]
    linear_combination z * a true * hf - a false * hg
  have e02 : pinCoeffs z a 0 * pairCoeffs b c 2 =
      pinCoeffs z a 2 * pairCoeffs b c 0 := by
    simp [pinCoeffs,pairCoeffs]
    linear_combination a true * hg - a false * hf
  have e12 : pinCoeffs z a 1 * pairCoeffs b c 2 =
      pinCoeffs z a 2 * pairCoeffs b c 1 := by
    simp [pinCoeffs,pairCoeffs]
    linear_combination a true * hf - z * a false * hg
  fin_cases i <;> fin_cases j <;> first | rfl | assumption | symm; assumption

private theorem pair_is_pinned (z : ℂ) (hz : z^2 ≠ 1)
    (a b c : Spinor) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : Phase z a b c) :
    ∃ k : ℂ, k ≠ 0 ∧ ∀ j, pairCoeffs b c j = k * pinCoeffs z a j := by
  obtain ⟨i,hi⟩ := pin_ne_zero z hz a ha
  have he (j : Fin 3) : pairCoeffs b c j =
      (pairCoeffs b c i / pinCoeffs z a i) * pinCoeffs z a j := by
    field_simp
    simpa [mul_comm] using pin_minors z a b c h i j
  refine ⟨_,?_,he⟩
  intro hk
  obtain ⟨j,hj⟩ := pair_ne_zero b c hb hc
  exact hj (by simp [he j,hk])

def pinQuadratic (z : ℂ) (a t : Spinor) : ℂ :=
  pinCoeffs z a 0 * (t true)^2 - pinCoeffs z a 1 * t false * t true +
    pinCoeffs z a 2 * (t false)^2

/-- The two roots of the pinned homogeneous quadratic, with multiplicities,
are the two other rays of any nonzero phase triple. -/
theorem pin_quadratic_factors (z : ℂ) (hz : z^2 ≠ 1)
    (a b c : Spinor) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : Phase z a b c) :
    ∃ k : ℂ, k ≠ 0 ∧ ∀ t, spinorDet b t * spinorDet c t = k * pinQuadratic z a t := by
  obtain ⟨k,hk,he⟩ := pair_is_pinned z hz a b c ha hb hc h
  refine ⟨k,hk,fun t => ?_⟩
  calc
    _ = pairCoeffs b c 0 * (t true)^2 - pairCoeffs b c 1 * t false * t true +
        pairCoeffs b c 2 * (t false)^2 := by simp [pairCoeffs,spinorDet]; ring
    _ = _ := by rw [he 0,he 1,he 2]; unfold pinQuadratic; ring

/-- A shared spin ray propagates the unordered set of its neighbours, in
homogeneous coordinates including infinity and the repeated-ray points. -/
theorem phase_completion_roots (z : ℂ) (hz : z^2 ≠ 1) (a b c b' c' : Spinor)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hb' : b' ≠ 0) (hc' : c' ≠ 0)
    (h : Phase z a b c) (h' : Phase z a b' c') (t : Spinor) :
    (spinorDet b t = 0 ∨ spinorDet c t = 0) ↔
      (spinorDet b' t = 0 ∨ spinorDet c' t = 0) := by
  obtain ⟨k,hk,he⟩ := pin_quadratic_factors z hz a b c ha hb hc h
  obtain ⟨k',hk',he'⟩ := pin_quadratic_factors z hz a b' c' ha hb' hc' h'
  calc
    _ ↔ spinorDet b t * spinorDet c t = 0 := mul_eq_zero.symm
    _ ↔ pinQuadratic z a t = 0 := by rw [he]; simp [hk]
    _ ↔ spinorDet b' t * spinorDet c' t = 0 := by rw [he']; simp [hk']
    _ ↔ _ := mul_eq_zero

end Baxter.XYZ
