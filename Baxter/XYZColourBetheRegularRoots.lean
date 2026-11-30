/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheOuterEigen
import Baxter.XYZColourBetheRootDomain

/-! Scalar regularity of the physical rapidities and construction of a
regular external spectral parameter outside finitely many sixth powers. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
variable {K : Type*} [Field K]

theorem regular_bethe_eigen (s u : K) (n : ℕ) (vs ws : List K) (win : RootRegular s vs ws)
    (external : ExternalRegular s u vs ws) (roots : outerRoots s n vs ws) (nested : nestedRoots s vs ws) :
    transferOp s u (betheWave s n vs ws)=betheValue s u n vs ws • betheWave s n vs ws := by
  classical
  obtain ⟨hu,unit,ani,sep⟩ := external
  let U := rootLabels vs ws
  let T : Set K := insert u U
  let S : Finset K := insert u vs.toFinset
  have orig {v : K} (hv : v∈vs) : v∈U := Or.inl hv
  have inn {v : K} (hv : v∈ws) : v∈U := Or.inr hv
  have closed (v) (h : v∈S) : v=u ∨ v∈vs := by simpa only [S,Finset.mem_insert,List.mem_toFinset] using h
  have includeS (v) (h : v∈S) : v∈T := (closed v h).elim (fun e => Or.inl e) (fun e => Or.inr (orig e))
  have nz (v) (h : v∈T) : v≠0 := by rcases h with rfl|e; exact hu; exact win.nonzero _ e
  have inj : Set.InjOn (fun z : K => z^6) T := by
    intro v hv w hw eq
    rcases hv with rfl|hv <;> rcases hw with rfl|hw
    · rfl
    · exact ((sep _ hw).1 eq).elim
    · exact ((sep _ hv).1 eq.symm).elim
    · exact win.powers hv hw eq
  have cross (v) (hv : v∈T) (w) (hw : w∈T) (ne : v≠w) : equalWeight s (v/w)≠0 := by
    rcases hv with rfl|hv <;> rcases hw with rfl|hw
    · exact (ne rfl).elim
    · exact crossing_nonzero (win.nonzero _ hw) (sep _ hw).2.1
    · exact crossing_nonzero hu (sep _ hv).2.2
    · exact win.exchange _ hv _ hw ne
  have divNZ (v) (h : v∈S) : distinctWeight s v≠0 := by
    rcases closed _ h with rfl|h
    · exact mul_ne_zero (pow_ne_zero _ win.deformation) (sub_ne_zero.mpr unit)
    · exact win.outerDistinct _ h
  have coef : Spectators s u vs S := {
    external := Finset.mem_insert_self _ _
    roots v hv := Finset.mem_insert_of_mem (List.mem_toFinset.mpr hv)
    nz v hv := nz v (includeS v hv)
    distinct := divNZ
    equal v hv := by
      rcases closed v hv with rfl|e
      · exact sub_ne_zero.mpr ani
      · exact win.outerEqual v e
    ratio := ratio_injective win.deformation win.anisotropy (inj.mono (fun _ hv => includeS _ hv)) divNZ
    inverseRatio := by
      intro v hv w hw h
      apply ratio_injective win.deformation win.anisotropy (inj.mono (fun _ hv => includeS _ hv)) divNZ hv hw
      simpa only [inv_div] using congrArg Inv.inv h
    cross v hv w hw ne := distinct_ratio_ne win.deformation (nz _ (includeS _ hw)) (fun e => ne (inj (includeS _ hv) (includeS _ hw) e)) }
  have noRoot (v) (hv : v∈U) : u≠v := fun e => (sep _ hv).1 (congrArg (·^6) e)
  have splits := List.nodup_append.mp win.simple
  have unique : (u::vs).Nodup := List.nodup_cons.mpr ⟨fun h => noRoot _ (orig h) rfl,splits.1⟩
  have inUnique (z) (hz : z∈S) : (z::ws).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,splits.2.1⟩
    rcases closed z hz with rfl|hv
    · exact fun h => noRoot _ (inn h) rfl
    · exact fun h => splits.2.2 z hv z h rfl
  exact bethe_eigen s u n vs ws win.deformation win.anisotropy S coef closed T includeS
    (fun w h => Or.inr (inn h)) nz inj cross unique inUnique roots nested

end Baxter.XYZ.Honeycomb.Bethe
