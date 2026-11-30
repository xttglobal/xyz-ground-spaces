/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootStrip
import Baxter.XYZColourRootThermodynamic
import Baxter.XYZColourPaddingPressure
import Baxter.XYZKagomeAxesConsequences
import Baxter.XYZEntropyEnclosure

noncomputable section
open Set Filter Real
open scoped Topology
namespace Baxter.XYZ.Honeycomb
open Bethe

private theorem massive_strips (s : ℝ) (hs : 0<s) (h1 : s<1) :
    ∃ q : ℕ → ℝ,Tendsto (fun n => log (q n)/(6*(n:ℝ))) atTop (𝓝 (2*massiveLogProduct (s^3)+log s)) ∧
      ∀ᶠ n in atTop,0<q n ∧ ∀ [NeZero n],HasPositiveStrip n s (q n) := by
  classical
  let T := (s+1)/2
  have st : s<T := by dsimp [T]; linarith
  have t1 : T<1 := by dsimp [T]; linarith
  have tp := hs.trans st
  have R0 := (pow_pos tp 3).le
  have R1 := pow_lt_one₀ tp.le t1 (by decide : 3≠0)
  obtain ⟨c,hc,N,large⟩ := large_symmetric_root_branch R0 R1
  let b : Icc 0 (T^3) := ⟨s^3,(pow_pos hs 3).le,pow_le_pow_left₀ hs.le st.le _⟩
  let W (n : ℕ) (hn : N≤2*n) := Classical.choice (large (2*n) hn)
  let w (n : ℕ) : Roots (2*n) := if h : N≤2*n then (W n h).roots b else (center,center)
  let q n := rootProduct (s^3) (w n).2
  have eventual : ∀ᶠ n : ℕ in atTop,N≤2*n := (eventually_ge_atTop N).mono fun n hn => by omega
  refine ⟨q,?_,?_⟩
  · rw [←root_density_pressure hs h1]
    apply finite_root_pressure_limit (pow_nonneg hs.le _) (pow_lt_one₀ hs.le h1 (by decide)) w
    filter_upwards [eventual] with n hn
    simp only [w,dif_pos hn]
    refine ⟨(W n hn).reflects b,(W n hn).equations b,fun t => ?_⟩
    have H := (W n hn).margin b t
    exact ⟨lt_of_lt_of_le (by linarith) H.1,lt_of_lt_of_le (by linarith) H.2⟩
  · filter_upwards [eventual,eventually_gt_atTop 0] with n hn hnp
    letI : NeZero n := ⟨hnp.ne'⟩
    have h := physical_strip_from_branch hs st t1 (W n hn)
    have eq : q n=rootProduct (s^3) ((W n hn).roots b).2 := by simp [q,w,hn]
    refine ⟨eq ▸ h.1,?_⟩
    intro _
    exact eq ▸ h.2

/-- Bulk growth of labelled proper honeycomb edge-colourings, with both
periods tending independently to infinity. -/
theorem honeycomb_colouring_entropy (x y : ℕ → ℕ) [∀ n,NeZero (x n)] [∀ n,NeZero (y n)]
    (gx : Tendsto x atTop atTop) (gy : Tendsto y atTop atTop) :
    Tendsto (fun n => log (Nat.card (Colouring (x n) (y n)))/(2*((x n*y n:ℕ):ℝ)))
      atTop (𝓝 ((log (Gamma (1/3))-2*log (Gamma (2/3)))/2)) := by
  have H := critical_pressure_of_strips (fun n _ => crystal_tile_bound (2*n)) massive_strips x y gx gy
  simpa only [rectangleRate,Nat.cast_mul,mul_assoc,criticalColourEntropy] using H

end Baxter.XYZ.Honeycomb

namespace Baxter.XYZ

/-- Residual entropy of the physical kagome spin Hamiltonian per spin.
Both periodic lengths can grow at arbitrary independent rates. -/
theorem kagome_residual_entropy (x y : ℕ → ℕ) [∀ n,NeZero (x n)] [∀ n,NeZero (y n)]
    (hx : ∀ n,2≤x n) (hy : ∀ n,2≤y n) (J : Fin 3 → ℝ) (hn : ∀ i,J i≠0)
    (hd : Function.Injective J) (hl : J 0*J 1+J 1*J 2+J 2*J 0=0) (hs : 0<J 0+J 1+J 2)
    (gx : Tendsto x atTop atTop) (gy : Tendsto y atTop atTop) :
    Tendsto (fun n => log (Module.finrank ℂ (physicalKagomeGround (x n) (y n) J))/
      (3*((x n*y n:ℕ):ℝ))) atTop (𝓝 ((2/3)*((log (Gamma (1/3))-2*log (Gamma (2/3)))/2))) :=
  physical_kagome_entropy_of_colouring x y hx hy J hn hd hl hs gx gy _
    (Honeycomb.honeycomb_colouring_entropy x y gx gy)

end Baxter.XYZ

