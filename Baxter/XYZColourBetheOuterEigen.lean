/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheMarkedTrace
import Baxter.XYZColourBetheAuxSpectrum
import Baxter.XYZColourBetheShuffle

/-! Finite nested Bethe eigenidentity for the three-colour
periodic monodromy. The two levels use the same polynomial R. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
variable {K : Type*} [Field K]

open scoped Classical in
def outerRoots (s : K) (n : ℕ) (vs ws : List K) := ∀ v∈vs,
  equalWeight s v^n*wantedProduct s v (vs.erase v)=distinctWeight s v^n*
    (vacuumFactor equalWeight s v (vs.erase v)/vacuumFactor distinctWeight s v (vs.erase v)*
      scatteringProduct (forwardF s) v ws)

def betheWave (s : K) (n : ℕ) (vs ws : List K) := taggedTensor s n vs (nestedWave s vs ws)

def betheValue (s u : K) (n : ℕ) (vs ws : List K) :=
  equalWeight s u^n*wantedProduct s u vs+
    distinctWeight s u^n*(nestedValue s u vs ws/vacuumFactor distinctWeight s u vs)

theorem bethe_eigen (s u : K) (n : ℕ) (vs ws : List K) (hs : s≠0) (h1 : 1-s^6≠0)
    (S : Finset K) (win : Spectators s u vs S) (labels : ∀ z∈S,z=u ∨ z∈vs)
    (S' : Set K) (mem : ∀ z∈S,z∈S') (inner : ∀ w∈ws,w∈S') (nz : ∀ z∈S',z≠0)
    (powers : Set.InjOn (fun z : K => z^6) S') (cross : ∀ z∈S',∀ r∈S',z≠r → equalWeight s (z/r)≠0)
    (uniq : (u::vs).Nodup) (simple : ∀ z∈S,(z::ws).Nodup)
    (first : outerRoots s n vs ws) (second : nestedRoots s vs ws) :
    transferOp s u (betheWave s n vs ws)=betheValue s u n vs ws • betheWave s n vs ws := by
  classical
  let H := nestedWave s vs ws
  let f (qs : List K) (ds : List (Fin 2)) := H (siteColours qs ds)
  have U (k : ℕ) (qs : List K) : taggedTensor s k qs H=tensorWord s k qs (f qs) :=
    tagged_tensorWord s k qs H
  have row (z : K) (hz : z∈S) : (thinEntry s z 0 0+thinEntry s z 1 1) H=nestedValue s z vs ws • H :=
    nested_eigen s z vs ws hs S' (mem z hz) inner nz powers cross (simple z hz) second
  have wanted := marked_wanted s n u vs (f vs) (List.nodup_cons.mp uniq).1
    (nestedValue s u vs ws/vacuumFactor distinctWeight s u vs)
    (aux_evaluation s u vs H _ (row u win.external) (fun z hz => win.cross u win.external z (win.roots z hz)
      (fun e => (List.nodup_cons.mp uniq).1 (e ▸ hz))))
  have killed (v : K) (hvS : v∈S) (ne : v≠u) : markedRow s n u (mark v) vs (f vs)=0 := by
    have hv := (labels v hvS).resolve_left ne
    let rest := vs.erase v
    have p : vs.Perm (v::rest) := List.perm_cons_erase hv
    have nd := p.nodup_iff.mp uniq.tail
    have clean := (List.nodup_cons.mp nd).1
    have inRest (z) (hz : z∈rest) := win.roots z (p.mem_iff.mpr (List.mem_cons_of_mem _ hz))
    have R (z) (hz : z∈rest) := win.cross v hvS z (inRest z hz) (fun e => clean (e ▸ hz))
    let C := vacuumFactor equalWeight s v rest/vacuumFactor distinctWeight s v rest*scatteringProduct (forwardF s) v ws
    have coeff : nestedValue s v vs ws=(1-s^6)*vacuumFactor distinctWeight s v rest*C := by
      have factor (w : K → K → K) : vacuumFactor w s v vs=vacuumFactor w s v (v::rest) := (p.map _).prod_eq
      rw [show nestedValue s v vs ws=nestedValue s v (v::rest) ws from by simp only [nestedValue,factor],nestedValue_at_site s v (win.nz v hvS)]
      dsimp only [C]
      field_simp [vacuumFactor_nonzero s v rest R]
    have eq (k : ℕ) : tensorWord s k vs (f vs)=tensorWord s k (v::rest) (f (v::rest)) := by
      rw [←U,←U]
      exact tagged_perm s k p H (nested_cov s vs ws) S (win.roots) win.nz (fun a ha b hb ab => cross a (mem a ha) b (mem b hb) ab)
    rw [marked_transport s n u vs (v::rest) (f vs) (f (v::rest)) S win uniq p eq]
    apply marked_root s n u v rest (f (v::rest)) ne.symm clean (win.nz u win.external) (win.nz v hvS)
      (win.cross u win.external v hvS ne.symm) (win.cross v hvS u win.external ne) C (first v hv)
    apply aux_spectral_evaluation s v (win.nz v hvS) h1 rest H C _ R
    rw [←coeff]
    exact row v hvS
  change transferOp s u (taggedTensor s n vs H)=_ • taggedTensor s n vs H
  rw [U,marked_trace s n u vs (f vs) S win uniq,Finset.sum_eq_single u]
  · exact wanted
  · exact killed
  · intro h
    exact (h win.external).elim

end Baxter.XYZ.Honeycomb.Bethe
