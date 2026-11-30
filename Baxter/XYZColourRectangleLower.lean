/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourPackingRate

noncomputable section
open Filter Real
open scoped Topology
namespace Baxter.XYZ.Honeycomb

private def tileLower (w L : ℕ) (q C : ℝ) :=
  (log q-log 3)/(2*w)+(log C/(2*w)-3*log 4)/(L:ℝ)-3*log 4/(L:ℝ)^2

private theorem extracted_log {w m F N : ℕ} (hw : 0<w) (hm : 0<m) (hF : 0<F)
    {q C : ℝ} (hq : 0<q) (hC : 0<C)
    (lower : C*q^(m*w)≤(N:ℝ))
    (count : N^m≤(3^(m*w))^m*(4^(3*(m*w+1))*F)^2) :
    tileLower w (m*w) q C≤log F/((m*w:ℕ):ℝ)^2 := by
  let L := m*w
  have wp : 0<(w:ℝ) := by exact_mod_cast hw
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have fp : 0<(F:ℝ) := by exact_mod_cast hF
  have bnd : (C*q^L)^m≤((3:ℝ)^L)^m*((4:ℝ)^(3*(L+1))*F)^2 :=
    (pow_le_pow_left₀ (by positivity) lower m).trans (by exact_mod_cast count)
  have b := Real.log_le_log (pow_pos (mul_pos hC (pow_pos hq _)) _) bnd
  rw [Real.log_mul (by positivity) (by positivity)] at b
  simp only [Real.log_pow,Real.log_mul hC.ne' (pow_pos hq _).ne',
    Real.log_mul (pow_pos (by norm_num : (0:ℝ)<4) _).ne' fp.ne'] at b
  dsimp only [L] at b
  push_cast at b
  unfold tileLower
  push_cast
  field_simp
  nlinarith only [b,mul_pos mp wp]

/-- A uniform lower return bound at one strip width gives an asymptotic
lower bound after extraction and independent insertion of its finite pieces. -/
theorem rectangular_strip_lower (x y : ℕ → ℕ) [∀ n,NeZero (x n)] [∀ n,NeZero (y n)]
    (hx : Tendsto x atTop atTop) (hy : Tendsto y atTop atTop) (w : ℕ) (hw : 0<w)
    (N : ℕ → ℕ) {q C : ℝ} (hq : 0<q) (hC : 0<C) (p : ℕ)
    (cyl : ∀ L,p≤L → C*q^L≤(N L:ℝ))
    (tile : ∀ m : ℕ,0<m → ∃ F : ℕ,0<F ∧ (N (m*w))^m≤(3^(m*w))^m*(4^(3*(m*w+1))*F)^2 ∧
      ∀ X Y : ℕ,8≤X → 8≤Y →
        F^(18*packingBlocks X (m*w)*packingBlocks Y (m*w))≤Nat.card (Colouring X Y)) :
    ∀ a,a<(log q-log 3)/(2*w) → ∀ᶠ n in atTop,a<rectangleRate (x n) (y n) := by
  have grow : Tendsto (fun m : ℕ => m*w) atTop atTop :=
    tendsto_atTop_atTop.mpr fun k => ⟨k,fun m hm => hm.trans (Nat.le_mul_of_pos_right m hw)⟩
  have lr : Tendsto (fun m : ℕ => ((m*w:ℕ):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have r1 := (tendsto_const_nhds (x:=log C/(2*w)-3*log 4)).div_atTop lr
  have r2 := (tendsto_const_nhds (x:=3*log 4)).div_atTop ((tendsto_pow_atTop (by decide : 2≠0)).comp lr)
  have lim : Tendsto (fun m => tileLower w (m*w) q C) atTop (𝓝 ((log q-log 3)/(2*w))) := by
    simpa only [tileLower,Function.comp_apply,add_zero,sub_zero] using
      ((tendsto_const_nhds (x:=(log q-log 3)/(2*w))).add r1).sub r2
  intro a ha
  obtain ⟨m,hma,hmp,hml⟩ := ((lim.eventually_const_lt ha).and
    ((eventually_gt_atTop 0).and (grow.eventually_ge_atTop p))).exists
  obtain ⟨F,hf,ex,ins⟩ := tile m hmp
  exact rectangular_packing_limit x y hx hy _ F (Nat.mul_pos hmp hw) hf ins a
    (hma.trans_le (extracted_log hw hmp hf hq hC (cyl _ hml) ex))

/-- Vary the balanced strip width after taking the large-rectangle lower
bound. The discarded lateral seam costs log(3) per strip row. -/
theorem rectangular_lower_limit (x y : ℕ → ℕ) [∀ n,NeZero (x n)] [∀ n,NeZero (y n)]
    {p : ℝ} (q : ℕ → ℝ) (h : Tendsto (fun m => log (q m)/(6*(m:ℝ))) atTop (𝓝 p))
    (lower : ∀ᶠ m : ℕ in atTop,∀ a,a<(log (q m)-log 3)/(2*(6*(m:ℝ))) →
      ∀ᶠ n in atTop,a<rectangleRate (x n) (y n)) :
    ∀ a,a<p/2 → ∀ᶠ n in atTop,a<rectangleRate (x n) (y n) := by
  have e := tendsto_const_div_atTop_nhds_zero_nat ((log 3)/6)
  have lim : Tendsto (fun m : ℕ => (log (q m)-log 3)/(2*(6*(m:ℝ)))) atTop (𝓝 (p/2)) := by
    have lim := (h.sub e).div_const 2
    simp only [sub_zero] at lim
    apply lim.congr
    intro m
    ring
  intro a ha
  obtain ⟨m,hm,hl⟩ := (lower.and (lim.eventually_const_lt ha)).exists
  exact hm a hl

end Baxter.XYZ.Honeycomb

