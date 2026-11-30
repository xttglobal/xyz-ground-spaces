/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourPressureBound
import Baxter.XYZEntropy

noncomputable section
open Filter Real
open scoped Topology
namespace Baxter.XYZ.Honeycomb

/-- Entropy per honeycomb vertex of a finite physical colouring torus. -/
def rectangleRate (x y : ℕ) := log (Nat.card (Colouring x y))/(2*(x:ℝ)*y)

/-- Logarithmic form of the physical six-copy transfer bound. All seam
terms are uniform in the aspect ratio of the rectangle. -/
theorem rectangle_log_upper {x y : ℕ} [NeZero x] [NeZero y] {s q : ℝ} (hs : 0<s) (hq : 0<q)
    (h : (Nat.card (Colouring x y):ℝ)^6≤
      (3^y*(x+1:ℝ)^3)^6*(3^(6*x)*(q/s^(2*(3*(2*x))))^y)) :
    rectangleRate x y≤log q/(12*x)-log s+log 3/(2*x)+(log 3+3)/(2*y) := by
  have xp : 0<(x:ℝ) := by exact_mod_cast NeZero.pos x
  have yp : 0<(y:ℝ) := by exact_mod_cast NeZero.pos y
  have cp : 0<(Nat.card (Colouring x y):ℝ) := by exact_mod_cast colouringCount_pos x y
  have lh := Real.log_le_log (pow_pos cp 6) h
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)] at lh
  simp only [Real.log_pow] at lh
  rw [Real.log_mul (by positivity) (by positivity),Real.log_div hq.ne' (pow_pos hs _).ne'] at lh
  simp only [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at lh
  have logx : log ((x:ℝ)+1)≤x := by simpa using Real.log_le_sub_one_of_pos (show 0<(x:ℝ)+1 by positivity)
  unfold rectangleRate
  field_simp
  nlinarith only [lh,logx]

/-- A strip pressure limit and the physical finite bound imply an upper
bound on every sequence with independently growing periods. -/
theorem rectangular_upper_limit (x y : ℕ → ℕ) [∀ n,NeZero (x n)] [∀ n,NeZero (y n)]
    (hx : Tendsto x atTop atTop) (hy : Tendsto y atTop atTop) {s p : ℝ} (hs : 0<s)
    (q : ℕ → ℝ) (limit : Tendsto (fun m => log (q m)/(6*(m:ℝ))) atTop (𝓝 p))
    (bound : ∀ᶠ m in atTop,0<q m ∧ ∀ l : ℕ,0<l → (Nat.card (Colouring m l):ℝ)^6≤
      (3^l*(m+1:ℝ)^3)^6*(3^(6*m)*(q m/s^(2*(3*(2*m))))^l)) :
    ∀ b,p/2-log s<b → ∀ᶠ n in atTop,rectangleRate (x n) (y n)<b := by
  have xs := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp hx
  have ys := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp hy
  have a : Tendsto (fun n => log 3/(2*(x n:ℝ))) atTop (𝓝 0) := by
    simpa only [div_div,Function.comp_apply] using (tendsto_const_nhds (x:=log 3/2)).div_atTop xs
  have b : Tendsto (fun n => (log 3+3)/(2*(y n:ℝ))) atTop (𝓝 0) := by
    simpa only [div_div,Function.comp_apply] using (tendsto_const_nhds (x:=(log 3+3)/2)).div_atTop ys
  have h := ((((limit.comp hx).div_const 2).sub_const (log s)).add a).add b
  simp only [add_zero] at h
  intro c hc
  filter_upwards [hx.eventually bound,h.eventually_lt_const hc] with n hn hl
  apply (rectangle_log_upper hs hn.1 (hn.2 _ (NeZero.pos _))).trans_lt
  convert hl using 1
  dsimp only [Function.comp_apply]
  ring

end Baxter.XYZ.Honeycomb

