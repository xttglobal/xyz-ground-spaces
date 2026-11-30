/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourPhysicalBranch
import Baxter.XYZColourRectangleLower
import Baxter.XYZColourPressureSeries

noncomputable section
open Matrix Filter Real
open scoped Topology
namespace Baxter.XYZ.Honeycomb

/-- The common finite triangle needed in the lower count, stated solely
in terms of the physical crystalline cylinder and periodic colourings. -/
def crystalTileBound (k : ℕ) [NeZero (3*k)] :=
  ∀ m : ℕ,0<m → let L := m*(3*k)
    ∃ F : ℕ,0<F ∧ ((colourTransfer (3*k)^L) (phaseWord k 0) (phaseWord k 0))^m≤
      (3^L)^m*(4^(3*(L+1))*F)^2 ∧ ∀ X Y : ℕ,8≤X → 8≤Y →
      F^(18*packingBlocks X L*packingBlocks Y L)≤Nat.card (Colouring X Y)

def HasPositiveStrip (n : ℕ) [NeZero n] (s q : ℝ) :=
  ∃ v : BalancedCut (2*n) → ℝ,(∀ i,0<v i) ∧ crystalPopulation (3*(2*n)) (fun _ => 2*n) s *ᵥ v=q • v

/-- The same positive strip eigenvalue bounds the physical rate from both
sides, with the upper rate displaced only by the local deformed-weight factor. -/
theorem physical_pressure_window (tile : ∀ n : ℕ, [NeZero n] → crystalTileBound (2*n))
    (X Y : ℕ → ℕ) [∀ n,NeZero (X n)] [∀ n,NeZero (Y n)] (hx : Tendsto X atTop atTop)
    (hy : Tendsto Y atTop atTop) {s p : ℝ} (hs : 0<s) (h1 : s≤1)
    (q : ℕ → ℝ) (limit : Tendsto (fun n => log (q n)/(6*(n:ℝ))) atTop (𝓝 p))
    (strip : ∀ᶠ n in atTop,0<q n ∧ ∀ [NeZero n],HasPositiveStrip n s (q n)) :
    (∀ a,a<p/2 → ∀ᶠ n in atTop,a<rectangleRate (X n) (Y n)) ∧
      (∀ b,p/2-log s<b → ∀ᶠ n in atTop,rectangleRate (X n) (Y n)<b) := by
  constructor
  · apply rectangular_lower_limit X Y q limit
    filter_upwards [strip,eventually_gt_atTop 0] with n ⟨hq,h⟩ hn
    letI : NeZero n := ⟨hn.ne'⟩
    obtain ⟨v,vp,ev⟩ := h
    obtain ⟨C,Cp,r,lo⟩ := crystalline_cylinder_lower (2*n) (by omega) hs h1 (q n) hq v vp ev 0
    have H := rectangular_strip_lower X Y hx hy (3*(2*n)) (by omega)
      (fun y => (colourTransfer (3*(2*n))^y) (phaseWord (2*n) 0) (phaseWord (2*n) 0)) hq Cp r lo (tile n)
    simpa only [Nat.cast_mul,Nat.cast_ofNat,show (3:ℝ)*(2*(n:ℝ))=6*n by ring] using H
  · apply rectangular_upper_limit X Y hx hy hs q limit
    filter_upwards [strip,eventually_gt_atTop 0] with n ⟨hq,h⟩ hn
    letI : NeZero n := ⟨hn.ne'⟩
    refine ⟨hq,fun l hl => ?_⟩
    letI : NeZero l := ⟨hl.ne'⟩
    obtain ⟨v,vp,ev⟩ := h
    exact physical_count_deformed_bound n l hs h1 (q n) hq v vp ev

def criticalColourEntropy := (log (Gamma (1/3))-2*log (Gamma (2/3)))/2

/-- Two-dimensional critical entropy follows from the finite balanced
eigenbranches and their one-dimensional root pressure. -/
theorem critical_pressure_of_strips (tile : ∀ n : ℕ, [NeZero n] → crystalTileBound (2*n))
    (strip : ∀ s : ℝ,0<s → s<1 → ∃ q : ℕ → ℝ,
      Tendsto (fun n => log (q n)/(6*(n:ℝ))) atTop (𝓝 (2*massiveLogProduct (s^3)+log s)) ∧
      ∀ᶠ n in atTop,0<q n ∧ ∀ [NeZero n],HasPositiveStrip n s (q n))
    (X Y : ℕ → ℕ) [∀ n,NeZero (X n)] [∀ n,NeZero (Y n)] (hx : Tendsto X atTop atTop)
    (hy : Tendsto Y atTop atTop) : Tendsto (fun n => rectangleRate (X n) (Y n)) atTop (𝓝 criticalColourEntropy) := by
  have powlim : Tendsto (fun s : ℝ => s^3) (𝓝[<] (1:ℝ)) (𝓝 1) := by
    simpa using ((continuous_pow 3).continuousAt (x:=(1:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have prod := massive_product_critical_limit.comp powlim
  have logs : Tendsto log (𝓝[<] (1:ℝ)) (𝓝 0) := by
    simpa using (continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.mono_left nhdsWithin_le_nhds
  let H (s : ℝ) := (2*massiveLogProduct (s^3)+log s)/2
  have left : Tendsto H (𝓝[<] (1:ℝ)) (𝓝 criticalColourEntropy) := by
    convert (((prod.const_mul 2).add logs).div_const 2) using 1
    · rfl
    · unfold criticalColourEntropy; ring
  have right : Tendsto (fun s => H s-log s) (𝓝[<] (1:ℝ)) (𝓝 criticalColourEntropy) := by
    simpa only [sub_zero] using left.sub logs
  have pos : ∀ᶠ s in 𝓝[<] (1:ℝ),0<s := (lt_mem_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  have lt : ∀ᶠ s in 𝓝[<] (1:ℝ),s<1 := self_mem_nhdsWithin
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨s,hs,h1,ht⟩ := (pos.and (lt.and (left.eventually_const_lt ha))).exists
    obtain ⟨q,lim,w⟩ := strip s hs h1
    exact (physical_pressure_window tile X Y hx hy hs h1.le q lim w).1 a ht
  · intro b hb
    obtain ⟨s,hs,h1,ht⟩ := (pos.and (lt.and (right.eventually_lt_const hb))).exists
    obtain ⟨q,lim,w⟩ := strip s hs h1
    exact (physical_pressure_window tile X Y hx hy hs h1.le q lim w).2 b ht

end Baxter.XYZ.Honeycomb

