/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheEndpoint
import Baxter.XYZColourBetheNonzero
import Baxter.XYZColourPhysicalBetheValue
import Baxter.XYZColourOnShell
import Baxter.XYZColourBranchStrip

noncomputable section
open Set Filter Real Matrix
open scoped Topology
namespace Baxter.XYZ.Honeycomb.Bethe

private theorem small_bethe_spectrum {n : ℕ} [NeZero n] : HasSmallCrystalSpectrum n := by
  have hn : 0<n := NeZero.pos _
  have hm : 0<2*n := by omega
  obtain ⟨ε,he,non⟩ := physical_betheWave_interval hm
  refine ⟨ε,he,?_⟩
  intro s hs h1 hb hε
  let r : SmallDeformation := ⟨s^3,(pow_pos hs 3).le,hb⟩
  let w := crystalBranch hm r.property.1 r.property.2
  have eqs : RealRootEquations (s^3) w := crystalBranch_equations hm r.property.1 r.property.2
  have sy := crystalBranch_reflects hm r.property.1 r.property.2
  have reg := physical_roots_regular hm hs h1 sy eqs
  have poles := physical_rapidity_poles hn hs h1 sy eqs
  have shell := physical_on_shell hn hs h1 sy eqs
  have V := non r (pow_pos hs 3) hε (s:ℂ) (by change (s:ℂ)^3=((s^3:ℝ):ℂ); push_cast; rfl)
  have H := bethe_population_spectrum (3*(2*n)) s hs h1 _ _ (fun _ => 2*n)
    (fun _ => by rw [Nat.cast_mul,ZMod.natCast_self,zero_mul]) reg (fun v h => h.elim (poles.1 v) (poles.2 v))
    shell.1 shell.2 ⟨crystallineCut (2*n) 0,V⟩
  rwa [physical_bethe_value hn hs h1 sy eqs] at H

/-- The physical positive strip eigenvalue on the centered regular branch. -/
theorem physical_strip_from_branch {n : ℕ} [NeZero n] {S T c : ℝ} (hS : 0<S)
    (hST : S<T) (hT : T<1)
    (W : SymmetricRootBranch (2*n) (T^3) c (pow_nonneg (hS.trans hST).le _)) :
    let b : Icc 0 (T^3) := ⟨S^3,(pow_pos hS 3).le,pow_le_pow_left₀ hS.le hST.le 3⟩
    let q := rootProduct (S^3) (W.roots b).2
    0<q ∧ HasPositiveStrip n S q :=
  physical_strip_of_local_spectrum hS hST hT W small_bethe_spectrum

end Baxter.XYZ.Honeycomb.Bethe

