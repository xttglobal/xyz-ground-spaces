/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZEntropyProduct

noncomputable section
open Filter Real
open scoped Topology
namespace Baxter.XYZ

private def partialSquare : ℕ → ℚ
  | 0 => 1
  | n+1 => partialSquare n * ((3*(n:ℚ)+2)^2/((3*n+1)*(3*n+3)))

private def lowerTail (n : ℕ) : ℚ := (9*n+3)/(9*n+2)
private def upperTail (n : ℕ) : ℚ := (9*n+2)/(9*n+1)

private theorem part_pos (n : ℕ) : 0<partialSquare n := by
  induction n with
  | zero => norm_num [partialSquare]
  | succ n ih => unfold partialSquare; positivity

private theorem bounds_step (n : ℕ) (hn : 1≤n) :
    partialSquare n * lowerTail n ≤ partialSquare (n+1) * lowerTail (n+1) ∧
    partialSquare (n+1) * upperTail (n+1) ≤ partialSquare n * upperTail n := by
  have h : (1:ℚ)≤n := by exact_mod_cast hn
  simp only [partialSquare,mul_assoc]
  constructor <;> apply mul_le_mul_of_nonneg_left _ (part_pos n).le
  · simp only [lowerTail,Nat.cast_add,Nat.cast_one]
    field_simp
    nlinarith
  · simp only [upperTail,Nat.cast_add,Nat.cast_one]
    field_simp
    nlinarith

private theorem tail_limits :
    Tendsto (fun n : ℕ => (lowerTail (n+1):ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (upperTail (n+1):ℝ)) atTop (𝓝 1) := by
  have general (a b : ℝ) (h : 0<b) : Tendsto (fun n : ℕ => (9*((n:ℝ)+1)+a)/(9*(n+1)+b)) atTop (𝓝 1) := by
    have div := (tendsto_const_nhds (x:=a-b)).div_atTop
      (((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=1))).const_mul_atTop
        (by norm_num : (0:ℝ)<9) |>.atTop_add (tendsto_const_nhds (x:=b)))
    have hlim := (tendsto_const_nhds (x:=1)).add div
    rw [add_zero] at hlim
    apply hlim.congr
    intro n
    have hden : 9*((n:ℝ)+1)+b≠0 := by positivity
    field_simp
    ring
  constructor
  · simpa [lowerTail] using general 3 2 (by norm_num)
  · simpa [upperTail] using general 2 1 (by norm_num)

private theorem exp_double_logProduct (n : ℕ) :
    Real.exp (2*baxterLogProduct n)=(partialSquare (n+1):ℝ) := by
  have P (n : ℕ) : (partialSquare n:ℝ)=∏ j ∈ Finset.range n,((3*(j:ℝ)+2)^2/((3*j+1)*(3*j+3))) := by
    induction n with
    | zero => simp [partialSquare]
    | succ n ih => rw [Finset.prod_range_succ]; simp only [partialSquare,Rat.cast_mul,Rat.cast_div,
        Rat.cast_pow,Rat.cast_add,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one,ih]
  rw [P]
  unfold baxterLogProduct
  rw [← mul_assoc,show (2:ℝ)*(1/2)=1 by norm_num,one_mul,Real.exp_sum]
  exact Finset.prod_congr rfl (fun j _ => Real.exp_log (by positivity))

/-- Rational bounds on the candidate honeycomb growth constant obtained
from 64 factors and telescoping error bounds. It rounds to 1.20872. -/
theorem baxter_five_decimals :
    let W := Real.exp ((Real.log (Real.Gamma (1/3))-2*Real.log (Real.Gamma (2/3)))/2)
    (1208715/1000000:ℝ)<W ∧ W<(1208720/1000000:ℝ) := by
  let u := (Real.log (Real.Gamma (1/3))-2*Real.log (Real.Gamma (2/3)))/2
  have hseq : Tendsto (fun n : ℕ => (partialSquare (n+1):ℝ)) atTop (𝓝 (Real.exp (2*u))) :=
    (Real.continuous_exp.continuousAt.tendsto.comp (baxter_log_product_limit.const_mul 2)).congr exp_double_logProduct
  have L := hseq.mul tail_limits.1
  have U := hseq.mul tail_limits.2
  simp only [mul_one] at L U
  have step (j : ℕ) : partialSquare 64*lowerTail 64≤partialSquare (64+j)*lowerTail (64+j) ∧
      partialSquare (64+j)*upperTail (64+j)≤partialSquare 64*upperTail 64 := by
    induction j with
    | zero => exact ⟨le_rfl,le_rfl⟩
    | succ j ih =>
      have b := bounds_step (64+j) (by omega)
      exact ⟨ih.1.trans b.1,b.2.trans ih.2⟩
  have lower := le_of_tendsto_of_tendsto tendsto_const_nhds L
    (show ∀ᶠ n : ℕ in atTop, (partialSquare 64:ℝ)*lowerTail 64≤(partialSquare (n+1):ℝ)*lowerTail (n+1) from by
      filter_upwards [eventually_ge_atTop 64] with n hn
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 64≤n+1 by omega)
      rw [hj]; exact_mod_cast (step j).1)
  have upper := le_of_tendsto_of_tendsto U tendsto_const_nhds
    (show ∀ᶠ n : ℕ in atTop, (partialSquare (n+1):ℝ)*upperTail (n+1)≤(partialSquare 64:ℝ)*upperTail 64 from by
      filter_upwards [eventually_ge_atTop 64] with n hn
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 64≤n+1 by omega)
      rw [hj]; exact_mod_cast (step j).2)
  have h64 : (1208715/1000000:ℚ)^2<partialSquare 64*lowerTail 64 ∧
      partialSquare 64*upperTail 64<(1208720/1000000:ℚ)^2 := by norm_num [partialSquare,lowerTail,upperTail]
  have l : (1208715/1000000:ℝ)^2<(partialSquare 64:ℝ)*lowerTail 64 := by
    have E := (Rat.cast_lt (K:=ℝ)).mpr h64.1
    push_cast at E
    exact E
  have h : (partialSquare 64:ℝ)*upperTail 64<(1208720/1000000:ℝ)^2 := by
    have E := (Rat.cast_lt (K:=ℝ)).mpr h64.2
    push_cast at E
    exact E
  have sq : Real.exp (2*u)=(Real.exp u)^2 := by rw [two_mul,Real.exp_add,pow_two]
  rw [sq] at lower upper
  have pos := Real.exp_pos u
  change _<Real.exp u ∧ Real.exp u<_
  constructor <;> nlinarith

end Baxter.XYZ
