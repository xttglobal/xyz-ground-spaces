/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZLattices
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open Matrix
namespace Baxter.XYZ

private theorem phase_unit {n : ℕ} [NeZero n] (v : ZMod n) : ‖ZMod.stdAddChar v‖=1 := by
  simp [ZMod.stdAddChar_apply]

def waveStep (n : ℕ) := ‖Complex.exp (Complex.I * ((2*Real.pi/n:ℝ):ℂ))-1‖

private theorem character_step (n : ℕ) [NeZero n] : ‖ZMod.stdAddChar (1:ZMod n)-1‖=waveStep n := by
  have he : ZMod.stdAddChar (1:ZMod n) = Complex.exp (Complex.I * ((2*Real.pi/n:ℝ):ℂ)) := by
    have h := ZMod.stdAddChar_coe (N:=n) (1:ℤ)
    simpa [mul_comm,mul_left_comm,mul_assoc,div_eq_mul_inv] using h
  rw [waveStep,he]

theorem waveStep_le (n : ℕ) : waveStep n ≤ 2*Real.pi/n := by
  rw [waveStep]
  simpa only [Real.norm_eq_abs,abs_of_nonneg (show 0≤2*Real.pi/n by positivity)] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2*Real.pi/n))

private theorem unit_step {n : ℕ} [NeZero n] (a b : ZMod n)
    (hab : b=a ∨ b=a+1 ∨ a=b+1) : ‖ZMod.stdAddChar b-ZMod.stdAddChar a‖ ≤ waveStep n := by
  have step (u : ZMod n) : ‖ZMod.stdAddChar (u+1)-ZMod.stdAddChar u‖=waveStep n := by
    rw [AddChar.map_add_eq_mul,← mul_sub_one,norm_mul,phase_unit,one_mul,character_step]
  rcases hab with rfl|rfl|rfl
  · simpa only [sub_self,norm_zero] using (show 0≤waveStep n from norm_nonneg _)
  · exact (step _).le
  · rw [norm_sub_rev]; exact (step _).le

/-- A Fourier mode in the longer direction. Translation by three preserves
all colours and gives a nontrivial character on the trial vector. -/
theorem torus_wave_sharp {x y : ℕ} [NeZero x] [NeZero y] (hx : 3∣x) (hy : 3∣y) (hL : 4≤max x y) :
    ∃ (φ : Cell x y → ℂ) (d : Cell x y) (a : ℂ), a≠1 ∧ (∀ u, Complex.normSq (φ u)=1) ∧
      (∀ u, triColour hx hy (u+d)=triColour hx hy u) ∧ (∀ u, φ (u+d)=a*φ u) ∧
      ∀ v j, Complex.normSq (φ (triSites v j)-φ v.1) ≤ (waveStep (max x y))^2 := by
  have char3 (n : ℕ) [NeZero n] (hn : 4≤n) : ZMod.stdAddChar (3:ZMod n) ≠ 1 := by
    intro he
    have h : (3:ZMod n)=0 := ZMod.injective_stdAddChar (he.trans (ZMod.stdAddChar.map_zero_eq_one).symm)
    have hdiv : n∣3 := (ZMod.natCast_eq_zero_iff 3 n).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0<3) hdiv
    omega
  have nrm (n : ℕ) [NeZero n] (u : ZMod n) : Complex.normSq (ZMod.stdAddChar u)=1 := by
    rw [← Complex.sq_norm,phase_unit,one_pow]
  by_cases hxy : x≤y
  · rw [max_eq_right hxy] at hL ⊢
    refine ⟨fun u => ZMod.stdAddChar u.2,(0,3),_,char3 y hL,fun u => nrm y u.2,?_,?_,?_⟩
    · rintro ⟨u,v⟩
      simp [triColour,-ZMod.castHom_apply]
      exact (map_natCast (ZMod.castHom hy (ZMod 3)) 3).trans (by decide)
    · rintro ⟨u,v⟩; exact (AddChar.map_add_eq_mul _ _ _).trans (mul_comm _ _)
    · rintro ⟨⟨u,v⟩,b⟩ j
      rw [← Complex.sq_norm]
      apply pow_le_pow_left₀ (norm_nonneg _) (unit_step v _ _) 2
      cases b <;> fin_cases j <;> simp [triSites,Matrix.cons_val]
  · have hyx := le_of_not_ge hxy
    rw [max_eq_left hyx] at hL ⊢
    refine ⟨fun u => ZMod.stdAddChar u.1,(3,0),_,char3 x hL,fun u => nrm x u.1,?_,?_,?_⟩
    · rintro ⟨u,v⟩
      simp [triColour,-ZMod.castHom_apply]
      exact (map_natCast (ZMod.castHom hx (ZMod 3)) 3).trans (by decide)
    · rintro ⟨u,v⟩; exact (AddChar.map_add_eq_mul _ _ _).trans (mul_comm _ _)
    · rintro ⟨⟨u,v⟩,b⟩ j
      rw [← Complex.sq_norm]
      apply pow_le_pow_left₀ (norm_nonneg _) (unit_step u _ _) 2
      cases b <;> fin_cases j <;> simp [triSites,Matrix.cons_val]

theorem torus_wave {x y : ℕ} [NeZero x] [NeZero y] (hx : 3∣x) (hy : 3∣y) (hL : 8≤max x y) :
    ∃ (φ : Cell x y → ℂ) (d : Cell x y) (a : ℂ), a≠1 ∧ (∀ u, Complex.normSq (φ u)=1) ∧
      (∀ u, triColour hx hy (u+d)=triColour hx hy u) ∧ (∀ u, φ (u+d)=a*φ u) ∧
      ∀ v j, Complex.normSq (φ (triSites v j)-φ v.1) ≤ (4*Real.pi/(max x y:ℕ))^2 := by
  obtain ⟨φ,d,a,ha,hn,hc,hφ,H⟩ := torus_wave_sharp hx hy (by omega)
  refine ⟨φ,d,a,ha,hn,hc,hφ,fun v j => (H v j).trans ?_⟩
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (waveStep_le _).trans
  gcongr
  norm_num

end Baxter.XYZ
