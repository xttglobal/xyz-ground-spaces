/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRectangleUpper

noncomputable section
open Filter Real
open scoped Topology
namespace Baxter.XYZ.Honeycomb

def packingBlocks (x L : ℕ) := ((x-9)/L-1)/3

private theorem block_bounds (x L : ℕ) (hL : 0<L) :
    3*L*packingBlocks x L≤x ∧ x≤3*L*packingBlocks x L+(9+5*L) := by
  let a := (x-9)/L
  let b := packingBlocks x L
  have h₁ := Nat.mod_add_div (x-9) L
  have h₂ := Nat.mod_lt (x-9) hL
  have h₃ := Nat.mod_add_div (a-1) 3
  have h₄ := Nat.mod_lt (a-1) (by decide : 0<3)
  change (a-1)%3+3*b=a-1 at h₃
  change (x-9)%L+L*a=x-9 at h₁
  change 3*L*b≤x ∧ x≤3*L*b+(9+5*L)
  clear_value b
  clear_value a
  have low : 3*b≤a := by omega
  have high : a≤3*b+3 := by omega
  have u := Nat.mul_le_mul_left L low
  have v := Nat.mul_le_mul_left L high
  have re : L*(3*b)=3*L*b := by ring
  rw [re] at u
  rw [Nat.mul_add,re] at v
  change _*b≤x ∧ x≤_*b+_
  omega

theorem packing_ratio (x : ℕ → ℕ) [∀ n,NeZero (x n)] (hx : Tendsto x atTop atTop)
    (L : ℕ) (hL : 0<L) :
    Tendsto (fun n => (packingBlocks (x n) L:ℝ)/x n) atTop (𝓝 (1/(3*(L:ℝ)))) := by
  have xr : Tendsto (fun n => (x n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hx
  have Lp : 0<(L:ℝ) := by exact_mod_cast hL
  have er := (tendsto_const_nhds (x:=9+5*(L:ℝ))).div_atTop xr
  have ll := ((tendsto_const_nhds (x:=1)).sub er).div_const (3*(L:ℝ))
  simp only [sub_zero] at ll
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le ll tendsto_const_nhds
  · intro n
    have x₀ : 0<(x n:ℝ) := by exact_mod_cast NeZero.pos (x n)
    have bd : (x n:ℝ)≤3*L*(packingBlocks (x n) L:ℝ)+(9+5*L) := by exact_mod_cast (block_bounds _ L hL).2
    field_simp
    linarith only [bd]
  · intro n
    have x₀ : 0<(x n:ℝ) := by exact_mod_cast NeZero.pos (x n)
    have bd : 3*(L:ℝ)*(packingBlocks (x n) L:ℝ)≤x n := by exact_mod_cast (block_bounds _ L hL).1
    field_simp
    linarith only [bd]

/-- Independent insertion of six triangular sectors at each of three
centre cosets turns one fixed patch count into a two-dimensional lower
bound on every sequence of growing rectangles. -/
theorem rectangular_packing_limit (x y : ℕ → ℕ) [∀ n,NeZero (x n)] [∀ n,NeZero (y n)]
    (hx : Tendsto x atTop atTop) (hy : Tendsto y atTop atTop) (L F : ℕ) (hL : 0<L) (hF : 0<F)
    (insert : ∀ X Y : ℕ,8≤X → 8≤Y →
      F^(18*packingBlocks X L*packingBlocks Y L)≤Nat.card (Colouring X Y)) :
    ∀ a,a<log F/(L:ℝ)^2 → ∀ᶠ n in atTop,a<rectangleRate (x n) (y n) := by
  have px := packing_ratio x hx L hL
  have py := packing_ratio y hy L hL
  have h := (px.mul py).const_mul (9*log (F:ℝ))
  have Lr : (L:ℝ)≠0 := by exact_mod_cast hL.ne'
  have val : 9*log (F:ℝ)*(1/(3*L)*(1/(3*L)))=log F/(L:ℝ)^2 := by field_simp; ring
  rw [val] at h
  intro a ha
  filter_upwards [h.eventually_const_lt ha,hx.eventually_ge_atTop 8,hy.eventually_ge_atTop 8] with n hn xn yn
  have Fr : 0<(F:ℝ) := by exact_mod_cast hF
  have lower : ((F:ℝ)^(18*packingBlocks (x n) L*packingBlocks (y n) L))≤Nat.card (Colouring (x n) (y n)) := by
    exact_mod_cast insert _ _ xn yn
  have loglower := Real.log_le_log (pow_pos Fr _) lower
  rw [Real.log_pow] at loglower
  push_cast at loglower
  have xp : 0<(x n:ℝ) := by exact_mod_cast NeZero.pos (x n)
  have yp : 0<(y n:ℝ) := by exact_mod_cast NeZero.pos (y n)
  apply hn.trans_le
  unfold rectangleRate
  field_simp
  nlinarith only [loglower]

end Baxter.XYZ.Honeycomb

